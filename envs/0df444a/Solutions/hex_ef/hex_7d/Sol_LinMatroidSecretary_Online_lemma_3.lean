-- Prove2me | solution 1 for LinMatroidSecretary.Online.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:06:39.03385+00:00
-- url     : https://prove2.me/submissions/b7f32c84-6cb9-4514-a6c2-f693fd608453

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm
import Theorems.hex_9f.hex_58.Thm_LinMatroidSecretary_Online_lemma_1
import Theorems.hex_11.hex_de.Thm_LinMatroidSecretary_Online_lemma_2
import Theorems.hex_55.hex_30.Thm_LinMatroidSecretary_Online_tbl_facts
import Theorems.hex_97.hex_23.Thm_LinMatroidSecretary_Online_lp_rational
import Theorems.hex_1f.hex_49.Thm_LinMatroidSecretary_Online_alg1_accept
import Theorems.hex_20.hex_fa.Thm_LinMatroidSecretary_Online_prob_facts

open LinMatroidSecretary.Online

namespace L3aux

noncomputable section

variable {F : Type*} [Field F] {d : ℕ}

def QR : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

lemma mem_QR {x : ℝ} : x ∈ QR ↔ ∃ q : ℚ, x = (q : ℝ) := by
  unfold QR
  rw [RingHom.mem_fieldRange]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩

lemma muY_apply {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι)
    (μ : ι → Dist F d) (p : ι → Submodule F (Fin d → F) → ℝ) (U : Submodule F (Fin d → F)) :
    muY v Y μ p U = (Y.card : ℝ)⁻¹ * ∑ e ∈ Y, (μ e).sum (fun W a => a * ((1 - p e W) *
      (if W = U then 1 else 0) + p e W * (if W ⊔ Submodule.span F {v e} = U then 1 else 0))) := by
  unfold muY
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun W _ => ?_
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]

lemma mass_fintype [Fintype (Submodule F (Fin d → F))] (μ : Dist F d) :
    (μ.sum fun _ a => a) = ∑ W, μ W :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

lemma muY_isDist [Fintype (Submodule F (Fin d → F))] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (v : ι → Fin d → F) (Y : Finset ι) (hY : Y.Nonempty)
    (μ : ι → Dist F d) (p : ι → Submodule F (Fin d → F) → ℝ)
    (hμ : ∀ e ∈ Y, IsDistOn (μ e) (spanOf v (Y.erase e)))
    (hp : ∀ e ∈ Y, ∀ W ∈ (μ e).support, 0 ≤ p e W ∧ p e W ≤ 1) :
    IsDistOn (muY v Y μ p) (spanOf v Y) := by
  have hcard : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro U
    rw [muY_apply]
    refine mul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun e he => ?_)
    refine Finset.sum_nonneg fun W hW => ?_
    obtain ⟨h0, h1⟩ := hp e he W hW
    have := (hμ e he).1 W
    refine mul_nonneg this ?_
    have : 0 ≤ 1 - p e W := by linarith
    split_ifs <;> nlinarith
  · rw [mass_fintype]
    simp_rw [muY_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ e ∈ Y, (∑ U, (μ e).sum (fun W a => a * ((1 - p e W) *
      (if W = U then 1 else 0) + p e W * (if W ⊔ Submodule.span F {v e} = U then 1 else 0)))) = 1 := by
      intro e he
      unfold Finsupp.sum
      rw [Finset.sum_comm]
      have hg : ∀ W, ∑ U : Submodule F (Fin d → F), ((1 - p e W) *
          (if W = U then (1:ℝ) else 0) + p e W * (if W ⊔ Submodule.span F {v e} = U then 1 else 0))
          = 1 := by
        intro W
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        ring
      simp_rw [← Finset.mul_sum, hg, mul_one]
      exact (hμ e he).2.1
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
  · intro U hU
    rw [Finsupp.mem_support_iff] at hU
    by_contra hcon
    apply hU
    rw [muY_apply]
    rw [Finset.sum_eq_zero, mul_zero]
    intro e he
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun W hW => ?_
    have hWs := (hμ e he).2.2 W hW
    have hsub : spanOf v (Y.erase e) ≤ spanOf v Y :=
      Submodule.span_mono (Set.image_mono (by simp))
    have hve : Submodule.span F {v e} ≤ spanOf v Y := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨e, by simpa using he, rfl⟩
    show μ e W * _ = 0
    rw [if_neg, if_neg]
    · ring
    · rintro rfl; exact hcon (sup_le (hWs.trans hsub) hve)
    · rintro rfl; exact hcon (hWs.trans hsub)

lemma muY_rat {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι)
    (μ : ι → Dist F d) (p : ι → Submodule F (Fin d → F) → ℝ)
    (hμ : ∀ e ∈ Y, ∀ W, ∃ q : ℚ, μ e W = (q : ℝ)) (hp : ∀ e W, ∃ q : ℚ, p e W = (q : ℝ))
    (U : Submodule F (Fin d → F)) : ∃ q : ℚ, muY v Y μ p U = (q : ℝ) := by
  rw [← mem_QR, muY_apply]
  refine QR.mul_mem (QR.inv_mem (mem_QR.2 ⟨Y.card, by simp⟩)) (QR.sum_mem fun e he => ?_)
  unfold Finsupp.sum
  refine QR.sum_mem fun W _ => ?_
  obtain ⟨a, ha⟩ := hμ e he W
  obtain ⟨b, hb⟩ := hp e W
  dsimp only
  rw [ha, hb]
  refine mem_QR.2 ⟨a * ((1 - b) * (if W = U then 1 else 0) +
    b * (if W ⊔ Submodule.span F {v e} = U then 1 else 0)), ?_⟩
  push_cast
  split_ifs <;> push_cast <;> ring

lemma single_isDist (S : Submodule F (Fin d → F)) :
    IsDistOn (Finsupp.single (⊥ : Submodule F (Fin d → F)) (1 : ℝ)) S := by
  refine ⟨fun W => ?_, ?_, fun W hW => ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [Finsupp.sum_single_index rfl]
  · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hW
    subst hW; exact bot_le

lemma expect_single (f : Submodule F (Fin d → F) → ℝ) :
    expect (Finsupp.single (⊥ : Submodule F (Fin d → F)) (1 : ℝ)) f = f ⊥ := by
  unfold expect; rw [Finsupp.sum_single_index (by simp)]; ring

lemma single_dimInv (k : ℕ) (hk : 1 ≤ k) :
    DimInvariant (Finsupp.single (⊥ : Submodule F (Fin d → F)) (1 : ℝ)) k k := by
  intro L
  unfold DimIneqAt
  rw [expect_single]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp [dimInter, div_self hk']

lemma single_rat (U : Submodule F (Fin d → F)) :
    ∃ q : ℚ, (Finsupp.single (⊥ : Submodule F (Fin d → F)) (1 : ℝ)) U = (q : ℝ) := by
  rw [Finsupp.single_apply]; split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- The deterministic table invariants. -/
theorem tableInv [Fintype F] {R : Type*} [Fintype R] [LinearOrder R] (v : R → Fin d → F)
    (k : ℕ) (hk : 1 ≤ k) : ∀ m : ℕ, ∀ X : Finset R, X.card = m →
    IsDistOn (muSet v k X) (spanOf v X) ∧ (k ≤ X.card → DimInvariant (muSet v k X) X.card k) ∧
    (k < X.card → LPFeasible v X k (fun e => muSet v k (X.erase e)) (pSet v k X)) ∧
    (∀ U, ∃ q : ℚ, muSet v k X U = (q : ℝ)) ∧ (∀ e W, ∃ q : ℚ, pSet v k X e W = (q : ℝ)) := by
  letI : Fintype (Submodule F (Fin d → F)) := Fintype.ofFinite _
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro X hXm
  by_cases hle : X.card ≤ k
  · obtain ⟨hmu, hp⟩ := (tbl_facts v k X).1 hle
    rw [hmu]
    refine ⟨single_isDist _, fun hk' => ?_, fun h => absurd h (by omega), single_rat,
      fun e W => ⟨0, by rw [hp]; simp⟩⟩
    have : X.card = k := le_antisymm hle hk'
    rw [this]; exact single_dimInv k hk
  · have hlt : k < X.card := by omega
    obtain ⟨hrec, hoff, hfeas, hrat, -⟩ := (tbl_facts v k X).2 hlt
    have IHc : ∀ e ∈ X, IsDistOn (muSet v k (X.erase e)) (spanOf v (X.erase e)) ∧
        (k ≤ (X.erase e).card → DimInvariant (muSet v k (X.erase e)) (X.erase e).card k) ∧
        (∀ U, ∃ q : ℚ, muSet v k (X.erase e) U = (q : ℝ)) := by
      intro e he
      have hc : (X.erase e).card = X.card - 1 := Finset.card_erase_of_mem he
      obtain ⟨h1, h2, -, h4, -⟩ := IH (X.erase e).card (by omega) (X.erase e) rfl
      exact ⟨h1, h2, h4⟩
    have hstand : StandingFamily v X k (fun e => muSet v k (X.erase e)) := by
      intro e he
      have hc : (X.erase e).card = X.card - 1 := Finset.card_erase_of_mem he
      exact ⟨(IHc e he).1, (IHc e he).2.1 (by omega)⟩
    obtain ⟨p0, hp0⟩ := lemma_2 v X k hk hlt _ hstand
    have hF := hfeas ⟨p0, hp0⟩
    obtain ⟨p1, hp1, hp1r⟩ := lp_rational v X k (fun e => muSet v k (X.erase e))
      (fun e he W => (IHc e he).2.2 W) ⟨p0, hp0⟩
    have hpr := hrat ⟨p1, hp1, hp1r⟩
    have hdist : ∀ e ∈ X, IsDistOn (muSet v k (X.erase e)) (spanOf v (X.erase e)) :=
      fun e he => (IHc e he).1
    have hp01 := hF.1.1
    obtain ⟨-, -, hDI⟩ := lemma_1 v X k hk hlt _ hdist (pSet v k X) hp01
    refine ⟨?_, fun _ => ?_, fun _ => hF, ?_, hpr⟩
    · rw [hrec]
      exact muY_isDist v X (Finset.card_pos.1 (by omega)) _ _ hdist hp01
    · rw [hrec]; exact hDI hF.2
    · intro U; rw [hrec]
      exact muY_rat v X _ _ (fun e he W => (IHc e he).2.2 W) hpr U

/-- Unified recursion: for every nonempty `X`, `µ_X` is given by (2). -/
theorem muSet_rec [Fintype F] {R : Type*} [Fintype R] [LinearOrder R] (v : R → Fin d → F)
    (k : ℕ) (X : Finset R) (hX : 1 ≤ X.card) :
    muSet v k X = muY v X (fun e => muSet v k (X.erase e)) (pSet v k X) := by
  by_cases hle : X.card ≤ k
  · obtain ⟨hmu, hp⟩ := (tbl_facts v k X).1 hle
    have hc : ∀ e ∈ X, muSet v k (X.erase e) = Finsupp.single ⊥ 1 := by
      intro e he
      have := Finset.card_erase_le (s := X) (a := e)
      exact ((tbl_facts v k (X.erase e)).1 (by omega)).1
    rw [hmu]
    ext U
    rw [muY_apply, Finset.sum_congr rfl (fun e he => by rw [hc e he])]
    simp only [hp, sub_zero, one_mul, zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun e _ => Finsupp.sum_single_index (by simp))]
    simp only [Finset.sum_const, nsmul_eq_mul, one_mul]
    have : (X.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : X.card ≠ 0)
    rw [Finsupp.single_apply]
    split_ifs <;> field_simp
  · exact ((tbl_facts v k X).2 (by omega)).1

end

end L3aux

namespace L3aux

noncomputable section

variable {F : Type*} [Field F] {d : ℕ}

lemma card_filter_lt (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < m).card = m := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < m).map Fin.valEmbedding =
      Finset.range m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, Finset.card_range]

variable {n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

lemma card_prefixSet (σ : Fin n ≃ R) (m : ℕ) (h : m ≤ n) : (prefixSet σ m).card = m := by
  unfold prefixSet
  rw [Finset.card_image_of_injective _ σ.injective, card_filter_lt n m h]

lemma mem_prefixSet (σ : Fin n ≃ R) (m : ℕ) (x : R) :
    x ∈ prefixSet σ m ↔ ((σ.symm x : Fin n) : ℕ) < m := by
  unfold prefixSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨σ.symm x, h, by simp⟩

lemma mem_prefixAlg (σ : Fin n ≃ R) (b : Fin n → Bool) (m : ℕ) (x : R) :
    x ∈ prefixAlg σ b m ↔ ((σ.symm x : Fin n) : ℕ) < m ∧ b (σ.symm x) = true := by
  unfold prefixAlg
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨σ.symm x, h, by simp⟩

lemma prefixSet_succ (σ : Fin n ≃ R) (m : ℕ) (hm : m < n) :
    prefixSet σ (m + 1) = insert (σ ⟨m, hm⟩) (prefixSet σ m) := by
  ext x
  rw [Finset.mem_insert, mem_prefixSet, mem_prefixSet]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · left; rw [← Equiv.symm_apply_eq]; ext; exact h
  · rintro (rfl | h)
    · simp
    · omega

lemma not_mem_prefixSet (σ : Fin n ≃ R) (m : ℕ) (hm : m < n) :
    σ ⟨m, hm⟩ ∉ prefixSet σ m := by
  rw [mem_prefixSet]; simp

lemma prefixAlg_succ (σ : Fin n ≃ R) (b : Fin n → Bool) (m : ℕ) (hm : m < n) :
    prefixAlg σ b (m + 1) =
      if b ⟨m, hm⟩ = true then insert (σ ⟨m, hm⟩) (prefixAlg σ b m) else prefixAlg σ b m := by
  ext x
  have key : ((σ.symm x : Fin n) : ℕ) = m ↔ x = σ ⟨m, hm⟩ := by
    rw [← Equiv.symm_apply_eq]; constructor
    · intro h; ext; exact h
    · rintro h; rw [h]
  split_ifs with hb
  · rw [Finset.mem_insert, mem_prefixAlg, mem_prefixAlg]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (key.1 h)
    · rintro (rfl | ⟨h1, h2⟩)
      · simp [hb]
      · exact ⟨by omega, h2⟩
  · rw [mem_prefixAlg, mem_prefixAlg]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact ⟨h, h2⟩
      · exfalso; have := key.1 h; subst this; simp at h2; exact hb h2
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma not_mem_prefixAlg (σ : Fin n ≃ R) (b : Fin n → Bool) (m : ℕ) (hm : m < n) :
    σ ⟨m, hm⟩ ∉ prefixAlg σ b m := by
  rw [mem_prefixAlg]; simp

lemma prefixAlg_zero (σ : Fin n ≃ R) (b : Fin n → Bool) : prefixAlg σ b 0 = ∅ := by
  ext x; rw [mem_prefixAlg]; simp

lemma alg_eq_prefixAlg (σ : Fin n ≃ R) (b : Fin n → Bool) : alg σ b = prefixAlg σ b n := by
  unfold alg prefixAlg
  congr 1; ext t; simp [t.isLt]

lemma tbl_p_bounds (k : ℕ) : ∀ (m : ℕ) (l : Fin m → Fin d → F) (j : Fin m) (W),
    0 ≤ (tbl k m l).p j W ∧ (tbl k m l).p j W ≤ 1
  | 0, _, j, _ => j.elim0
  | m + 1, l, j, W => by
    rw [tbl]
    split_ifs with h
    · simp
    · dsimp only
      unfold chooseP
      dsimp only
      split_ifs with h1 h2
      · have hs := (Classical.choose_spec h1).1
        by_cases hW : W ∈ ((tbl k m (l ∘ j.succAbove)).μ).support
        · exact hs.1.1.1 j (Finset.mem_univ _) W hW
        · rw [hs.2 j W hW]; simp
      · have hs := Classical.choose_spec h2
        by_cases hW : W ∈ ((tbl k m (l ∘ j.succAbove)).μ).support
        · exact hs.1.1.1 j (Finset.mem_univ _) W hW
        · rw [hs.2 j W hW]; simp
      · simp

lemma alg1_valid (k : ℕ) : (alg1 (n := n) (d := d) (F := F) k).Valid := by
  intro t vs cmp b
  unfold alg1
  dsimp only
  split_ifs
  · simp
  · exact tbl_p_bounds k _ _ _ _

lemma alg1_indep (k : ℕ) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (hpos : 0 < runProb (alg1 k) v σ b) : LinearIndepOn F v (alg σ b : Set R) := by
  have hacc : ∀ t : Fin n, b t = true → acceptProb (alg1 k) v σ b t ≠ 0 := by
    intro t hbt h0
    have : runProb (alg1 k) v σ b = 0 := by
      unfold runProb
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_pos hbt]; exact h0)
    linarith
  have hnot : ∀ t : Fin n, b t = true →
      v (σ t) ∉ Submodule.span F (v '' (prefixAlg σ b t : Set R)) := by
    intro t hbt
    have h := hacc t hbt
    rw [alg1_accept] at h
    split_ifs at h with hk
    · exact absurd rfl h
    set X := prefixSet σ ((t : ℕ) + 1)
    have hXc : X.card = (t : ℕ) + 1 := card_prefixSet σ _ t.isLt
    have hkX : k < X.card := by omega
    have htX : σ t ∈ X := by rw [mem_prefixSet]; simp
    obtain ⟨-, hoff, hfeas, -, hinf⟩ := (tbl_facts v k X).2 hkX
    by_cases hF : ∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p
    · have hP := hfeas hF
      set W := Submodule.span F (v '' (prefixAlg σ b t : Set R))
      by_cases hW : W ∈ (muSet v k (X.erase (σ t))).support
      · intro hvW
        exact h (hP.1.2.1 (σ t) htX W hW (Or.inr hvW))
      · exact absurd (hoff _ _ hW) h
    · exact absurd (hinf hF _ _) h
  have main : ∀ m, m ≤ n → LinearIndepOn F v (prefixAlg σ b m : Set R) := by
    intro m
    induction m with
    | zero => intro; rw [prefixAlg_zero]; simp
    | succ m ih =>
      intro hm
      rw [prefixAlg_succ σ b m (by omega)]
      split_ifs with hb
      · rw [Finset.coe_insert, linearIndepOn_insert (by
          simpa using not_mem_prefixAlg σ b m (by omega))]
        exact ⟨ih (by omega), hnot ⟨m, by omega⟩ hb⟩
      · exact ih (by omega)
  rw [alg_eq_prefixAlg]; exact main n le_rfl

end

end L3aux

namespace L3aux

noncomputable section

variable {F : Type*} [Field F] {d : ℕ}

section probgen
variable {n : ℕ} {R : Type*} [Fintype R] [LinearOrder R] (π : Policy n d F) (v : R → Fin d → F)

lemma prob_congr {A B : (Fin n ≃ R) → (Fin n → Bool) → Prop} (h : ∀ σ b, A σ b ↔ B σ b) :
    prob π v A = prob π v B := by
  have : A = B := funext fun σ => funext fun b => propext (h σ b)
  rw [this]

lemma prob_false {A : (Fin n ≃ R) → (Fin n → Bool) → Prop} (h : ∀ σ b, ¬ A σ b) :
    prob π v A = 0 := by
  unfold prob
  simp [h]

lemma prob_fiber {α : Type*} [Fintype α] (g : (Fin n ≃ R) → (Fin n → Bool) → α)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop) :
    prob π v A = ∑ x, prob π v (fun σ b => A σ b ∧ g σ b = x) := by
  classical
  unfold prob
  rw [← Finset.mul_sum]; congr 1
  symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hA : A σ b
  · simp [hA]
  · simp [hA]

lemma prob_split_bool (t : Fin n) (A : (Fin n ≃ R) → (Fin n → Bool) → Prop) :
    prob π v A = prob π v (fun σ b => A σ b ∧ b t = true) +
      prob π v (fun σ b => A σ b ∧ b t = false) := by
  rw [prob_fiber π v (fun _ b => b t) A, Fintype.sum_bool]

end probgen

def spanAlg {n : ℕ} {R : Type*} [Fintype R] [LinearOrder R] (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (m : ℕ) : Submodule F (Fin d → F) :=
  Submodule.span F (v '' (prefixAlg σ b m : Set R))

variable {n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

lemma spanAlg_succ (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool) (m : ℕ)
    (hm : m < n) : spanAlg v σ b (m + 1) =
      if b ⟨m, hm⟩ = true then spanAlg v σ b m ⊔ Submodule.span F {v (σ ⟨m, hm⟩)}
      else spanAlg v σ b m := by
  unfold spanAlg
  rw [prefixAlg_succ σ b m hm]
  split_ifs
  · rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  · rfl

lemma prefixAlg_congr (σ σ' : Fin n ≃ R) (b b' : Fin n → Bool) (m : ℕ)
    (h : ∀ t : Fin n, (t : ℕ) < m → σ t = σ' t ∧ b t = b' t) :
    prefixAlg σ b m = prefixAlg σ' b' m := by
  unfold prefixAlg
  have hf : (Finset.univ.filter fun t : Fin n => (t : ℕ) < m ∧ b t = true) =
      (Finset.univ.filter fun t : Fin n => (t : ℕ) < m ∧ b' t = true) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h t h1).2 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h t h1).2 ▸ h2⟩
  rw [hf]
  refine Finset.image_congr ?_
  intro t ht
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
  exact (h t ht.1).1

lemma prefixSet_congr (σ σ' : Fin n ≃ R) (m : ℕ)
    (h : ∀ t : Fin n, (t : ℕ) < m → σ t = σ' t) :
    prefixSet σ m = prefixSet σ' m := by
  unfold prefixSet
  refine Finset.image_congr ?_
  intro t ht
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
  exact h t ht

lemma prefix_succ_iff (σ : Fin n ≃ R) (m : ℕ) (hm : m < n) (X : Finset R) (e : R)
    (he : e ∈ X) :
    (prefixSet σ (m + 1) = X ∧ σ ⟨m, hm⟩ = e) ↔ (prefixSet σ m = X.erase e ∧ σ ⟨m, hm⟩ = e) := by
  rw [prefixSet_succ σ m hm]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨?_, rfl⟩
    rw [← h, Finset.erase_insert (not_mem_prefixSet σ m hm)]
  · rintro ⟨h, rfl⟩
    exact ⟨by rw [h, Finset.insert_erase he], rfl⟩

lemma fact_ratio (n m : ℕ) (hm : m < n) :
    ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ) / ((n : ℝ) - m) =
      (((m + 1).factorial : ℝ) * ((n - (m + 1)).factorial : ℝ)) / (n.factorial : ℝ) *
        ((m : ℝ) + 1)⁻¹ := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
  have h1 : m + 1 + j - m = j + 1 := by omega
  have h2 : m + 1 + j - (m + 1) = j := by omega
  rw [h1, h2, Nat.factorial_succ j, Nat.factorial_succ m]
  have h3 : ((m + 1 + j : ℕ) : ℝ) - m = (j : ℝ) + 1 := by push_cast; ring
  rw [h3]
  have : (0 : ℝ) < (m + 1 + j).factorial := by exact_mod_cast Nat.factorial_pos _
  have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast
  field_simp

theorem probI [Fintype F] (k : ℕ) (hR : Fintype.card R = n) (v : R → Fin d → F) :
    ∀ m, m ≤ n → ∀ X : Finset R, X.card = m → ∀ U,
      prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X ∧ spanAlg v σ b m = U) =
        prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X) * muSet v k X U := by
  letI : Fintype (Submodule F (Fin d → F)) := Fintype.ofFinite _
  obtain ⟨-, -, hp3, hp4, hp5⟩ := prob_facts hR (alg1 (d := d) (F := F) k) v
  intro m
  induction m with
  | zero =>
    intro _ X hX U
    have hX0 : X = ∅ := Finset.card_eq_zero.1 hX
    subst hX0
    have hmu := ((tbl_facts v k (∅ : Finset R)).1 (by simp)).1
    rw [hmu, Finsupp.single_apply]
    have hsp : ∀ (σ : Fin n ≃ R) (b : Fin n → Bool), spanAlg v σ b 0 = (⊥ : Submodule F (Fin d → F)) := by
      intro σ b; unfold spanAlg; rw [prefixAlg_zero]; simp
    split_ifs with hU
    · subst hU; rw [mul_one]; exact prob_congr _ _ (fun σ b => by simp [hsp])
    · rw [mul_zero]; exact prob_false _ _ (fun σ b h => hU (by rw [← h.2, hsp]))
  | succ m ih =>
    intro hm X hX U
    have hmn : m < n := by omega
    set t : Fin n := ⟨m, hmn⟩ with ht
    set Pm : ℝ := ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ)
    -- the basic event A_{e,W}
    have hA : ∀ e ∈ X, ∀ W, prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧
        σ t = e ∧ spanAlg v σ b m = W) = Pm / ((n : ℝ) - m) * muSet v k (X.erase e) W := by
      intro e he W
      have hc : (X.erase e).card = m := by rw [Finset.card_erase_of_mem he]; omega
      have h5 := hp5 m hmn (X.erase e) hc e (Finset.notMem_erase e X)
        (fun σ b => spanAlg v σ b m = W) (by
          intro σ σ' b b' h
          unfold spanAlg
          rw [prefixAlg_congr σ σ' b b' m h])
      rw [h5, ih (by omega) (X.erase e) hc W, hp3 m (by omega) (X.erase e) hc]
      ring
    have hAb : ∀ e ∈ X, ∀ W,
        prob (alg1 (n := n) k) v (fun σ b => (prefixSet σ m = X.erase e ∧ σ t = e ∧
          spanAlg v σ b m = W) ∧ b t = true) = pSet v k X e W *
          prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧ σ t = e ∧
            spanAlg v σ b m = W) ∧
        prob (alg1 (n := n) k) v (fun σ b => (prefixSet σ m = X.erase e ∧ σ t = e ∧
          spanAlg v σ b m = W) ∧ b t = false) = (1 - pSet v k X e W) *
          prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧ σ t = e ∧
            spanAlg v σ b m = W) := by
      intro e he W
      refine hp4 t _ ?_ (pSet v k X e W) ?_
      · intro σ b b' h
        have : prefixAlg σ b m = prefixAlg σ b' m :=
          prefixAlg_congr σ σ b b' m (fun s hs => ⟨rfl, h s hs⟩)
        unfold spanAlg; rw [this]
      · rintro σ b ⟨h1, h2, h3⟩
        rw [alg1_accept]
        have hX' : prefixSet σ ((t : ℕ) + 1) = X :=
          ((prefix_succ_iff σ m hmn X e he).2 ⟨h1, h2⟩).1
        split_ifs with hkt
        · have : X.card ≤ k := by rw [hX]; exact hkt
          rw [((tbl_facts v k X).1 this).2]
        · rw [hX', h2]; unfold spanAlg at h3; rw [h3]
    -- decomposition of the left side
    have hL : ∀ e : R, prob (alg1 (n := n) k) v (fun σ b => (prefixSet σ (m + 1) = X ∧
        spanAlg v σ b (m + 1) = U) ∧ σ t = e) =
        if e ∈ X then ∑ W, Pm / ((n : ℝ) - m) * muSet v k (X.erase e) W *
          ((1 - pSet v k X e W) * (if W = U then 1 else 0) +
            pSet v k X e W * (if W ⊔ Submodule.span F {v e} = U then 1 else 0)) else 0 := by
      intro e
      split_ifs with he
      · rw [prob_fiber _ _ (fun σ b => spanAlg v σ b m)]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [prob_split_bool _ _ t]
        obtain ⟨hT, hF⟩ := hAb e he W
        have eT : prob (alg1 (n := n) k) v (fun σ b => (((prefixSet σ (m + 1) = X ∧
            spanAlg v σ b (m + 1) = U) ∧ σ t = e) ∧ spanAlg v σ b m = W) ∧ b t = true) =
            if W ⊔ Submodule.span F {v e} = U then pSet v k X e W *
              prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧ σ t = e ∧
                spanAlg v σ b m = W) else 0 := by
          split_ifs with hWU
          · rw [← hT]
            refine prob_congr _ _ (fun σ b => ?_)
            rw [spanAlg_succ v σ b m hmn]
            constructor
            · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
              exact ⟨((prefix_succ_iff σ m hmn X e he).1 ⟨h1, h3⟩).1, h3, h4⟩ |>
                fun x => ⟨x, h5⟩
            · rintro ⟨⟨h1, h3, h4⟩, h5⟩
              refine ⟨⟨⟨⟨((prefix_succ_iff σ m hmn X e he).2 ⟨h1, h3⟩).1, ?_⟩, h3⟩, h4⟩, h5⟩
              rw [if_pos h5, h4, h3, hWU]
          · refine prob_false _ _ (fun σ b h => hWU ?_)
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
            rw [spanAlg_succ v σ b m hmn, if_pos h5, h4, h3] at h2
            exact h2
        have eF : prob (alg1 (n := n) k) v (fun σ b => (((prefixSet σ (m + 1) = X ∧
            spanAlg v σ b (m + 1) = U) ∧ σ t = e) ∧ spanAlg v σ b m = W) ∧ b t = false) =
            if W = U then (1 - pSet v k X e W) *
              prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧ σ t = e ∧
                spanAlg v σ b m = W) else 0 := by
          split_ifs with hWU
          · rw [← hF]
            refine prob_congr _ _ (fun σ b => ?_)
            rw [spanAlg_succ v σ b m hmn]
            constructor
            · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
              exact ⟨⟨((prefix_succ_iff σ m hmn X e he).1 ⟨h1, h3⟩).1, h3, h4⟩, h5⟩
            · rintro ⟨⟨h1, h3, h4⟩, h5⟩
              refine ⟨⟨⟨⟨((prefix_succ_iff σ m hmn X e he).2 ⟨h1, h3⟩).1, ?_⟩, h3⟩, h4⟩, h5⟩
              rw [if_neg (fun hc => Bool.false_ne_true (h5.symm.trans hc)), h4, hWU]
          · refine prob_false _ _ (fun σ b h => hWU ?_)
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
            rw [spanAlg_succ v σ b m hmn, if_neg (fun hc => Bool.false_ne_true (h5.symm.trans hc)), h4] at h2
            exact h2
        rw [eT, eF, hA e he W]
        split_ifs <;> ring
      · refine prob_false _ _ (fun σ b h => he ?_)
        obtain ⟨⟨h1, -⟩, h3⟩ := h
        rw [← h1, ← h3, prefixSet_succ σ m hmn]
        exact Finset.mem_insert_self _ _
    rw [prob_fiber _ _ (fun σ b => σ t)]
    rw [Finset.sum_congr rfl (fun e _ => hL e)]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hp3 (m + 1) hm X hX, muSet_rec v k X (by omega), muY_apply, hX]
    have hratio : Pm / ((n : ℝ) - m) = (((m + 1).factorial : ℝ) *
        ((n - (m + 1)).factorial : ℝ)) / (n.factorial : ℝ) * ((m : ℝ) + 1)⁻¹ := fact_ratio n m hmn
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun W => by simp), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [hratio]
    push_cast
    ring

theorem probIV [Fintype F] (k : ℕ) (hR : Fintype.card R = n) (v : R → Fin d → F)
    (X : Finset R) (hkX : k < X.card)
    (hF : LPFeasible v X k (fun e => muSet v k (X.erase e)) (pSet v k X))
    (e : R) (he : e ∈ OPT F v X) (t : Fin n) (ht : (t : ℕ) + 1 = X.card) :
    prob (alg1 (n := n) k) v (fun σ b => prefixSet σ X.card = X ∧ σ t = e ∧ b t = true) =
      ((k : ℝ) / ((X.card : ℝ) - 1)) * prob (alg1 (n := n) k) v (fun σ b => prefixSet σ X.card = X ∧ σ t = e) := by
  letI : Fintype (Submodule F (Fin d → F)) := Fintype.ofFinite _
  obtain ⟨-, -, hp3, hp4, hp5⟩ := prob_facts hR (alg1 (d := d) (F := F) k) v
  obtain ⟨m, hmn⟩ := t
  simp only at ht
  have heX : e ∈ X := by
    classical
    have := he
    unfold OPT OrdinalMSP.Forbidden.opt at this
    exact (Finset.mem_filter.1 this).1
  have hc : (X.erase e).card = m := by rw [Finset.card_erase_of_mem heX]; omega
  set Pm : ℝ := ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ)
  have hA : ∀ W, prob (alg1 (n := n) k) v (fun σ b => prefixSet σ m = X.erase e ∧
      σ ⟨m, hmn⟩ = e ∧ spanAlg v σ b m = W) = Pm / ((n : ℝ) - m) * muSet v k (X.erase e) W := by
    intro W
    have h5 := hp5 m hmn (X.erase e) hc e (Finset.notMem_erase e X)
      (fun σ b => spanAlg v σ b m = W) (by
        intro σ σ' b b' h
        unfold spanAlg
        rw [prefixAlg_congr σ σ' b b' m h])
    rw [h5, probI k hR v m (by omega) (X.erase e) hc W, hp3 m (by omega) (X.erase e) hc]
    ring
  have hrw : ∀ σ : Fin n ≃ R, (prefixSet σ X.card = X ∧ σ ⟨m, hmn⟩ = e) ↔
      (prefixSet σ m = X.erase e ∧ σ ⟨m, hmn⟩ = e) := by
    intro σ; rw [← ht]; exact prefix_succ_iff σ m hmn X e heX
  have hR1 : prob (alg1 (n := n) k) v (fun σ b => prefixSet σ X.card = X ∧ σ ⟨m, hmn⟩ = e) =
      Pm / ((n : ℝ) - m) := by
    rw [prob_congr _ _ (B := fun σ b => prefixSet σ m = X.erase e ∧ σ ⟨m, hmn⟩ = e ∧ True)
      (fun σ b => by rw [hrw σ]; simp)]
    rw [hp5 m hmn (X.erase e) hc e (Finset.notMem_erase e X) (fun _ _ => True)
      (fun _ _ _ _ _ => Iff.rfl)]
    rw [prob_congr _ _ (B := fun σ _ => prefixSet σ m = X.erase e) (fun σ b => by simp),
      hp3 m (by omega) (X.erase e) hc]
    ring
  rw [hR1]
  rw [prob_congr _ _ (B := fun σ b => (prefixSet σ m = X.erase e ∧ σ ⟨m, hmn⟩ = e) ∧ b ⟨m, hmn⟩ = true)
    (fun σ b => by rw [← and_assoc, hrw σ])]
  rw [prob_fiber _ _ (fun σ b => spanAlg v σ b m)]
  have hterm : ∀ W, prob (alg1 (n := n) k) v (fun σ b => ((prefixSet σ m = X.erase e ∧ σ ⟨m, hmn⟩ = e) ∧
      b ⟨m, hmn⟩ = true) ∧ spanAlg v σ b m = W) =
      pSet v k X e W * (Pm / ((n : ℝ) - m) * muSet v k (X.erase e) W) := by
    intro W
    rw [← hA W]
    rw [prob_congr _ _ (B := fun σ b => (prefixSet σ m = X.erase e ∧ σ ⟨m, hmn⟩ = e ∧
      spanAlg v σ b m = W) ∧ b ⟨m, hmn⟩ = true) (fun σ b => by tauto)]
    refine (hp4 ⟨m, hmn⟩ _ ?_ (pSet v k X e W) ?_).1
    · intro σ b b' h
      have : prefixAlg σ b m = prefixAlg σ b' m :=
        prefixAlg_congr σ σ b b' m (fun s hs => ⟨rfl, h s hs⟩)
      unfold spanAlg; rw [this]
    · rintro σ b ⟨h1, h2, h3⟩
      rw [alg1_accept]
      have hX' : prefixSet σ (m + 1) = X :=
        ((prefix_succ_iff σ m hmn X e heX).2 ⟨h1, h2⟩).1
      simp only
      rw [if_neg (by omega), hX', h2]
      unfold spanAlg at h3; rw [h3]
  rw [Finset.sum_congr rfl (fun W _ => hterm W)]
  have h3 := hF.1.2.2 e he
  unfold expect at h3
  rw [Finsupp.sum_fintype _ _ (fun W => by simp)] at h3
  calc ∑ W, pSet v k X e W * (Pm / ((n : ℝ) - m) * muSet v k (X.erase e) W)
      = Pm / ((n : ℝ) - m) * ∑ W, muSet v k (X.erase e) W * pSet v k X e W := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
    _ = _ := by rw [h3]; ring

end

end L3aux

open L3aux in
theorem solution (F : Type*) [Field F] [Fintype F] (d n k : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) {R : Type*} [Fintype R] [LinearOrder R] (hR : Fintype.card R = n)
    (v : R → Fin d → F) (π : Policy n d F) (hπ : π = alg1 k) :
    π.Valid ∧
    (∀ (σ : Fin n ≃ R) (b : Fin n → Bool), 0 < runProb π v σ b →
      LinearIndepOn F v (alg σ b : Set R)) ∧
    ∀ X : Finset R,
      (k < X.card →
        LPFeasible v X k (fun e => muSet v k (X.erase e)) (pSet v k X)) ∧
      (∀ U : Submodule F (Fin d → F),
        prob π v (fun σ b => prefixSet σ X.card = X ∧
            Submodule.span F (v '' (prefixAlg σ b X.card : Set R)) = U) =
          prob π v (fun σ b => prefixSet σ X.card = X) * muSet v k X U) ∧
      (k ≤ X.card → DimInvariant (muSet v k X) X.card k) ∧
      (k < X.card → ∀ e ∈ OPT F v X, ∀ t : Fin n, (t : ℕ) + 1 = X.card →
        prob π v (fun σ b => prefixSet σ X.card = X ∧ σ t = e ∧ b t = true) =
          ((k : ℝ) / ((X.card : ℝ) - 1)) *
            prob π v (fun σ b => prefixSet σ X.card = X ∧ σ t = e)) ∧
      ((∀ U : Submodule F (Fin d → F), ∃ q : ℚ, muSet v k X U = (q : ℝ)) ∧
        ∀ e ∈ X, ∀ W ∈ (muSet v k (X.erase e)).support, ∃ q : ℚ, pSet v k X e W = (q : ℝ)) := by
  subst hπ
  refine ⟨alg1_valid k, fun σ b h => alg1_indep k v σ b h, fun X => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := tableInv v k hk X.card X rfl
  have hXn : X.card ≤ n := by rw [← hR]; exact Finset.card_le_univ X
  refine ⟨h3, fun U => probI k hR v X.card hXn X rfl U, h2,
    fun hkX e he t ht => probIV k hR v X hkX (h3 hkX) e he t ht, h4, fun e _ W _ => h5 e W⟩
