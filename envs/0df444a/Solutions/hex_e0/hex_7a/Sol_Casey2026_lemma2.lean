-- Prove2me | solution 1 for Casey2026.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:24:19.074527+00:00
-- url     : https://prove2.me/submissions/2ae32721-fd99-4ba6-9557-bed38e538397

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
set_option autoImplicit false
open Casey2026

theorem lemma1_aux {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Supports E (uniformLevel E W ℓ) W ∧
      ∀ P, Supports E P W →
        (∀ i ∈ levelSet E W ℓ, devPot E (uniformLevel E W ℓ) W i ℓ ≤ devPot E P W i ℓ) ∧
        ∀ c, devPower E (uniformLevel E W ℓ) W ℓ c ≤ devPower E P W ℓ c := by
  classical
  have hℓQ : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hpayU : ∀ (i : V) (c : C), (uniformLevel E W ℓ).pay i c =
      if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0 := fun i c => rfl
  have hremU : ∀ i : V, (uniformLevel E W ℓ).rem i =
      if sat E W i < ℓ then ((ℓ : ℚ) - sat E W i) / ℓ else 1 := fun i => rfl
  have hmaxU : ∀ i : V, maxPay (uniformLevel E W ℓ) W i ≤ 1 / (ℓ : ℚ) := by
    intro i
    unfold maxPay
    rw [Finset.fold_max_le]
    constructor
    · exact div_nonneg zero_le_one hℓQ.le
    · intro c _hc
      rw [hpayU]
      split_ifs <;> [exact le_rfl; exact div_nonneg zero_le_one hℓQ.le]
  have hpotU : ∀ i : V, sat E W i < ℓ → devPot E (uniformLevel E W ℓ) W i ℓ = 1 / (ℓ : ℚ) := by
    intro i hi
    unfold devPot
    rw [hremU, if_pos hi]
    have hdiff : ((ℓ : ℚ) - sat E W i) ≠ 0 := by
      have hlt : (sat E W i : ℚ) < ℓ := by exact_mod_cast hi
      exact sub_ne_zero.mpr (ne_of_gt hlt)
    have hratio : (((ℓ : ℚ) - sat E W i) / ℓ) / ((ℓ : ℚ) - sat E W i) = 1 / (ℓ : ℚ) := by
      field_simp
    rw [hratio]
    exact max_eq_left (hmaxU i)
  have hsuppU : Supports E (uniformLevel E W ℓ) W := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c
      rw [hpayU]
      split_ifs
      · exact div_nonneg zero_le_one hℓQ.le
      · exact le_rfl
    · intro i
      rw [hremU]
      split_ifs
      · apply div_nonneg _ hℓQ.le
        have hle : (sat E W i : ℚ) ≤ ℓ := by
          by_cases h : sat E W i < ℓ
          · have h2 : sat E W i ≤ ℓ := le_of_lt h
            exact_mod_cast h2
          · have h2 : ℓ ≤ sat E W i := Nat.le_of_not_lt h
            have h3 : (ℓ : ℚ) ≤ sat E W i := by exact_mod_cast h2
            linarith
        linarith
      · exact zero_le_one
    · intro i
      apply Finset.sum_eq_zero
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [hpayU, if_neg]
      rintro ⟨-, hmem⟩
      exact hc.2 (Finset.mem_inter.mp hmem).1
    · intro i
      by_cases hi : sat E W i < ℓ
      · rw [hremU, if_pos hi]
        have hstep : (∑ c, (uniformLevel E W ℓ).pay i c) =
            ∑ c, (if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0) :=
          Finset.sum_congr rfl (fun c _ => hpayU i c)
        rw [hstep, ← Finset.sum_filter]
        have h2 : Finset.univ.filter (fun c => sat E W i < ℓ ∧ c ∈ E.approves i ∩ W) =
            E.approves i ∩ W := by
          ext c
          simp [hi]
        rw [h2, Finset.sum_const, nsmul_eq_mul]
        have hsat : ((sat E W i : ℚ)) * (1 / (ℓ : ℚ)) +
            ((ℓ : ℚ) - sat E W i) / ℓ = 1 := by
          field_simp
          ring
        -- goal after rw: rem + sat * (1/ℓ) = 1, commuted
        have hcard : ((E.approves i ∩ W).card : ℚ) = (sat E W i : ℚ) := rfl
        rw [hcard]
        linarith [hsat]
      · rw [hremU, if_neg hi]
        have : (∑ c, (uniformLevel E W ℓ).pay i c) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          rw [hpayU, if_neg]
          rintro ⟨h, -⟩
          exact hi h
        rw [this]
        norm_num
    · intro c hc
      apply Finset.sum_eq_zero
      intro i _
      rw [hpayU, if_neg]
      rintro ⟨-, hmem⟩
      exact hc (Finset.mem_inter.mp hmem).2
  refine ⟨hsuppU, ?_⟩
  intro P hP
  obtain ⟨hpaynn, hremnn, hunapp, htot, hlose⟩ := hP
  have hmin : ∀ i ∈ levelSet E W ℓ, devPot E (uniformLevel E W ℓ) W i ℓ ≤ devPot E P W i ℓ := by
    intro i hiL
    have hi : sat E W i < ℓ := by
      unfold levelSet at hiL
      exact (Finset.mem_filter.mp hiL).2
    rw [hpotU i hi]
    unfold devPot
    set D := max (P.rem i / ((ℓ : ℚ) - sat E W i)) (maxPay P W i) with hD
    have hremle : P.rem i / ((ℓ : ℚ) - sat E W i) ≤ D := le_max_left _ _
    have hpayle : ∀ c ∈ W, P.pay i c ≤ D := by
      intro c hc
      have h1 : P.pay i c ≤ maxPay P W i := by
        unfold maxPay
        rw [Finset.le_fold_max]
        exact Or.inr ⟨c, hc, le_refl _⟩
      exact le_trans h1 (le_max_right _ _)
    have hpay0 : ∀ c : C, c ∉ E.approves i ∩ W → P.pay i c = 0 := by
      intro c hc
      by_cases hcA : c ∈ E.approves i
      · have hcW : c ∉ W := by
          intro hmem
          exact hc (Finset.mem_inter.mpr ⟨hcA, hmem⟩)
        have hsum0 := hlose c hcW
        exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => P.pay j c) (by intro j _; exact hpaynn j c)).mp hsum0 i (Finset.mem_univ i)
      · have hsum0 := hunapp i
        have hmem : c ∈ Finset.univ.filter (fun c => c ∉ E.approves i) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ c, hcA⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ.filter (fun c => c ∉ E.approves i))
          (f := fun c => P.pay i c) (by intro c _; exact hpaynn i c)).mp hsum0 c hmem
    have hsumW : (∑ c, P.pay i c) = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      exact hpay0 c hc
    have hsumle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤ (sat E W i : ℚ) * D := by
      have hle : (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤
          ∑ _c ∈ E.approves i ∩ W, D := by
        apply Finset.sum_le_sum
        intro c hc
        exact hpayle c (Finset.mem_inter.mp hc).2
      refine le_trans hle (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    have hdiffpos : (0 : ℚ) < (ℓ : ℚ) - sat E W i := by
      have hlt : (sat E W i : ℚ) < ℓ := by exact_mod_cast hi
      linarith
    have hrembound : P.rem i ≤ ((ℓ : ℚ) - sat E W i) * D := by
      have := (div_le_iff₀ hdiffpos).mp hremle
      linarith [this]
    have hone : (1 : ℚ) ≤ (ℓ : ℚ) * D := by
      have ht := htot i
      rw [hsumW] at ht
      have hle1 : P.rem i + (∑ c ∈ E.approves i ∩ W, P.pay i c) ≤
          ((ℓ : ℚ) - sat E W i) * D + (sat E W i : ℚ) * D :=
        add_le_add hrembound hsumle
      rw [ht] at hle1
      linarith [hle1]
    have hfin : (1 : ℚ) / (ℓ : ℚ) ≤ D := by
      rw [div_le_iff₀ hℓQ]
      linarith [hone]
    exact hfin
  constructor
  · exact hmin
  · intro c
    unfold devPower
    apply Finset.sum_le_sum
    intro i hi
    have hiL : i ∈ levelSet E W ℓ := by
      unfold approversIn at hi
      exact (Finset.mem_filter.mp hi).1
    exact hmin i hiL


theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) : EJRPlus E W ↔ EJRPlusPay E W := by
  classical
  have hpotU : ∀ (ℓ : ℕ) (i : V), sat E W i < ℓ →
      devPot E (uniformLevel E W ℓ) W i ℓ = 1 / (ℓ : ℚ) := by
    intro ℓ i hi
    have hℓQ : (0 : ℚ) < ℓ := by
      have : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega)
      exact_mod_cast this
    unfold devPot
    have hrem : (uniformLevel E W ℓ).rem i =
        if sat E W i < ℓ then ((ℓ : ℚ) - sat E W i) / ℓ else 1 := rfl
    rw [hrem, if_pos hi]
    have hdiff : ((ℓ : ℚ) - sat E W i) ≠ 0 := by
      have hlt : (sat E W i : ℚ) < ℓ := by exact_mod_cast hi
      exact sub_ne_zero.mpr (ne_of_gt hlt)
    have hratio : (((ℓ : ℚ) - sat E W i) / ℓ) / ((ℓ : ℚ) - sat E W i) = 1 / (ℓ : ℚ) := by
      field_simp
    rw [hratio]
    apply max_eq_left
    unfold maxPay
    rw [Finset.fold_max_le]
    constructor
    · exact div_nonneg zero_le_one hℓQ.le
    · intro c _hc
      show (uniformLevel E W ℓ).pay i c ≤ 1 / (ℓ : ℚ)
      show (if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0) ≤ _
      split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one hℓQ.le
  have hpowU : ∀ (ℓ : ℕ) (c : C), devPower E (uniformLevel E W ℓ) W ℓ c =
      ((approversIn E (levelSet E W ℓ) c).card : ℚ) * (1 / (ℓ : ℚ)) := by
    intro ℓ c
    unfold devPower
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (ℓ : ℚ)) (by
      intro i hi
      have hi2 : i ∈ levelSet E W ℓ := (Finset.mem_filter.mp hi).1
      have hi3 : sat E W i < ℓ := (Finset.mem_filter.mp hi2).2
      exact hpotU ℓ i hi3 : ∀ i ∈ approversIn E (levelSet E W ℓ) c,
        devPot E (uniformLevel E W ℓ) W i ℓ = 1 / (ℓ : ℚ))]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : ∀ (ℓ : ℕ) (S : Finset V) (c : C),
      (∀ i ∈ S, sat E W i < ℓ) → (∀ i ∈ S, c ∈ E.approves i) →
      S ⊆ approversIn E (levelSet E W ℓ) c := by
    intro ℓ S c hsat happ i hiS
    unfold approversIn levelSet
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ i, hsat i hiS⟩, happ i hiS⟩
  constructor
  · -- EJRPlus → EJRPlusPay
    intro hE ℓ h1 h2
    obtain ⟨hsuppU, hmin⟩ := lemma1_aux E W h1
    refine ⟨uniformLevel E W ℓ, hsuppU, ?_⟩
    intro c hc
    rw [hpowU]
    by_contra hge
    push_neg at hge
    have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have hcard : (ℓ : ℚ) * quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) := by
      have h1 : (ℓ : ℚ) * quota E ≤ (ℓ : ℚ) * (((approversIn E (levelSet E W ℓ) c).card : ℚ) * (1 / (ℓ : ℚ))) :=
        mul_le_mul_of_nonneg_left hge hℓpos.le
      have h2 : (ℓ : ℚ) * (((approversIn E (levelSet E W ℓ) c).card : ℚ) * (1 / (ℓ : ℚ))) =
          ((approversIn E (levelSet E W ℓ) c).card : ℚ) := by field_simp
      linarith [h1]
    exact hE ℓ h1 h2 (approversIn E (levelSet E W ℓ) c)
      ⟨hcard, by
        intro i hi
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
       ⟨c, hc, by
         intro i hi
         exact (Finset.mem_filter.mp hi).2⟩⟩
  · -- EJRPlusPay → EJRPlus
    intro hP ℓ h1 h2 S hdev
    obtain ⟨hsize, hsatS, c, hcW, happ⟩ := hdev
    obtain ⟨P, hPsupp, hPlt⟩ := hP ℓ h1 h2
    obtain ⟨hsuppU, hmin⟩ := lemma1_aux E W h1
    have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have hle1 : (S.card : ℚ) * (1 / (ℓ : ℚ)) ≤ devPower E (uniformLevel E W ℓ) W ℓ c := by
      rw [hpowU]
      have hsub' := hsub ℓ S c hsatS happ
      have hcardle : (S.card : ℚ) ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub'
      have hnn : (0 : ℚ) ≤ 1 / (ℓ : ℚ) := div_nonneg zero_le_one hℓpos.le
      exact mul_le_mul_of_nonneg_right hcardle hnn
    have hlt1 := hPlt c hcW
    have hle2 := (hmin P hPsupp).2 c
    have hge1 : (ℓ : ℚ) * quota E ≤ (S.card : ℚ) := hsize
    have hge2 : quota E ≤ (S.card : ℚ) * (1 / (ℓ : ℚ)) := by
      have h1 : (ℓ : ℚ) * quota E ≤ (ℓ : ℚ) * ((S.card : ℚ) * (1 / (ℓ : ℚ))) := by
        have heq : (ℓ : ℚ) * ((S.card : ℚ) * (1 / (ℓ : ℚ))) = (S.card : ℚ) := by field_simp
        rw [heq]
        exact hsize
      exact le_of_mul_le_mul_left h1 hℓpos
    linarith [hle1, hle2, hlt1, hge2]
