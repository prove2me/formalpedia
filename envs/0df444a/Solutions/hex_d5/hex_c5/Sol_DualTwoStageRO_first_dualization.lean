-- Prove2me | solution 1 for DualTwoStageRO.first_dualization
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:45:38.228486+00:00
-- url     : https://prove2.me/submissions/9856bc93-09f1-45d9-aba0-aff974559115

import Mathlib
import Definitions.hex_1a.hex_7d.Def_DualTwoStageRO_dualSet
import Definitions.hex_53.hex_c0.Def_DualTwoStageRO_Assumption1
import Theorems.hex_b2.hex_b9.Thm_DualTwoStageRO_lagrange_duality_refined_slater
import Theorems.hex_fc.hex_bc.Thm_DualTwoStageRO_inf_weighted_sum_eq_neg_inf_perspConj

open DualTwoStageRO Matrix

private lemma ereal_coe_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_neg_iSup' {ι : Sort*} (f : ι → EReal) :
    -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup f i)
  · rw [← neg_neg (⨅ i, -f i), EReal.neg_le_neg_iff]
    refine iSup_le fun i => ?_
    rw [← neg_neg (f i), EReal.neg_le_neg_iff]
    exact iInf_le (fun j => -f j) i

private lemma ereal_neg_iInf' {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, f i) = ⨆ i, -f i := by
  have h := ereal_neg_iSup' (fun i => -f i)
  simp only [neg_neg] at h
  rw [← h, neg_neg]

private lemma perspConj_ne_bot' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (t : ℝ) :
    perspConj g u t ≠ ⊥ := by
  unfold perspConj
  split_ifs with h1 h2
  · have hconj : ((-g 0 : ℝ) : EReal) ≤ conj g (t⁻¹ • u) := by
      unfold conj
      refine le_trans ?_ (le_iSup (fun y : Fin n → ℝ => (((t⁻¹ • u) ⬝ᵥ y - g y : ℝ) : EReal)) 0)
      simp
    have hmul : (t : EReal) * ((-g 0 : ℝ) : EReal) ≤ (t : EReal) * conj g (t⁻¹ • u) :=
      mul_le_mul_of_nonneg_left hconj (EReal.coe_nonneg.mpr (le_of_lt h1))
    rw [← EReal.coe_mul] at hmul
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hmul)
  · exact EReal.zero_ne_bot
  · exact top_ne_bot

private lemma ereal_coe_add_iInf {ι : Sort*} (C : ℝ) (f : ι → EReal) :
    (C : EReal) + (⨅ i, f i) = ⨅ i, ((C : EReal) + f i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i => add_le_add le_rfl (iInf_le f i)
  · set R : EReal := ⨅ i, ((C : EReal) + f i)
    have hle : ∀ i, R - (C : EReal) ≤ f i := by
      intro i
      have hi : R ≤ (C : EReal) + f i := iInf_le (fun j => (C : EReal) + f j) i
      cases hR : R with
      | bot => simp
      | top =>
        rw [hR] at hi
        cases hfi : f i with
        | top => simp
        | bot => rw [hfi] at hi; simp at hi
        | coe r => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        rw [hR] at hi
        cases hfi : f i with
        | top => simp
        | bot => rw [hfi] at hi; simp at hi
        | coe y =>
          rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have hinf : R - (C : EReal) ≤ ⨅ i, f i := le_iInf hle
    cases hR : R with
    | bot => exact bot_le
    | top =>
      rw [hR] at hinf
      have htop : (⊤ : EReal) - (C : EReal) = ⊤ := EReal.top_sub_coe C
      rw [htop, top_le_iff] at hinf
      rw [hinf, EReal.coe_add_top]
    | coe r =>
      rw [hR, ← EReal.coe_sub] at hinf
      have := add_le_add (le_refl (C : EReal)) hinf
      rw [← EReal.coe_add] at this
      have heq : C + (r - C) = r := by ring
      rw [heq] at this
      exact this

private lemma ereal_coe_add_iSup {ι : Sort*} (C : ℝ) (f : ι → EReal) :
    (C : EReal) + (⨆ i, f i) = ⨆ i, ((C : EReal) + f i) := by
  refine le_antisymm ?_ ?_
  · set R : EReal := ⨆ i, ((C : EReal) + f i)
    have hle : ∀ i, f i ≤ R - (C : EReal) := by
      intro i
      have hi : (C : EReal) + f i ≤ R := le_iSup (fun j => (C : EReal) + f j) i
      cases hR : R with
      | top => rw [EReal.top_sub_coe]; exact le_top
      | bot =>
        rw [hR] at hi
        cases hfi : f i with
        | bot => simp
        | top => rw [hfi, EReal.coe_add_top] at hi; exact absurd hi (by decide)
        | coe y => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        rw [hR] at hi
        cases hfi : f i with
        | bot => simp
        | top => rw [hfi, EReal.coe_add_top] at hi; exact absurd hi (not_le_of_gt (EReal.coe_lt_top _))
        | coe y =>
          rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have hsup : ⨆ i, f i ≤ R - (C : EReal) := iSup_le hle
    cases hR : R with
    | top => exact le_top
    | bot =>
      rw [hR] at hsup
      have hbot : (⊥ : EReal) - (C : EReal) = ⊥ := by simp
      rw [hbot, le_bot_iff] at hsup
      rw [hsup]; simp
    | coe r =>
      rw [hR, ← EReal.coe_sub] at hsup
      have := add_le_add (le_refl (C : EReal)) hsup
      rw [← EReal.coe_add] at this
      have heq : C + (r - C) = r := by ring
      rw [heq] at this
      exact this
  · refine iSup_le fun i => add_le_add le_rfl (le_iSup f i)

private lemma sum_eq_top_of_mem_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (htop : ∃ i ∈ s, f i = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  obtain ⟨i0, hi0, hfi0⟩ := htop
  rw [← Finset.add_sum_erase s f hi0, hfi0]
  have hrest_nb : ∑ i ∈ s.erase i0, f i ≠ ⊥ := by
    have hsub : ∀ i ∈ s.erase i0, f i ≠ ⊥ := fun i hi => hnb i (Finset.mem_of_mem_erase hi)
    generalize s.erase i0 = t at hsub ⊢
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr ⟨hsub a (Finset.mem_insert_self a t),
        ih (fun i hi => hsub i (Finset.mem_insert_of_mem hi))⟩
  exact EReal.top_add_of_ne_bot hrest_nb

theorem solution {nx ny nζ m1 m2 p : ℕ} (P : Problem nx ny nζ m1 m2 p)
    (hg : ∀ i, ConvexOn ℝ Set.univ (P.g i)) (x : Fin nx → ℝ) (ζ : Fin nζ → ℝ)
    (hrec : RecourseAt P x ζ) :
    innerValue P x ζ =
      ⨆ q ∈ dualSet P,
        ((∑ i, q.v i * P.f i x + ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
            q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - ∑ i, q.z i : ℝ) : EReal) := by
  obtain ⟨ybar, ⟨hybar_ineq, hybar_eq⟩, hybar_strict⟩ := hrec
  let φ : (Fin ny → ℝ) → ℝ := fun y => P.f 0 x + P.g 0 y
  let h : Fin m1 → (Fin ny → ℝ) → ℝ :=
    fun i y => ζ ⬝ᵥ (fun j => P.F i j x) + P.f i.succ x + P.g i.succ y
  let e : Fin m2 → ℝ := P.b x - P.A x *ᵥ ζ
  have hφ : ConvexOn ℝ Set.univ φ := (convexOn_const (P.f 0 x) convex_univ).add (hg 0)
  have hh : ∀ i, ConvexOn ℝ Set.univ (h i) :=
    fun i => (convexOn_const (ζ ⬝ᵥ (fun j => P.F i j x) + P.f i.succ x) convex_univ).add (hg i.succ)
  have hE : P.B *ᵥ ybar = e := by
    dsimp [e]; ext r
    have hr := congr_fun hybar_eq r
    simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
    linarith
  have hstrict : ∀ i, ¬ IsAffineFun (h i) → h i ybar < 0 := by
    intro i hnaff
    refine hybar_strict i (fun hgaff => hnaff ?_)
    obtain ⟨a, c, hac⟩ := hgaff
    refine ⟨a, ζ ⬝ᵥ (fun j => P.F i j x) + P.f i.succ x + c, fun y => ?_⟩
    dsimp [h]
    rw [hac y]
    ring
  have hfeas_set : {y : Fin ny → ℝ | (∀ i, h i y ≤ 0) ∧ P.B *ᵥ y = e} = innerFeasible P x ζ := by
    ext y
    simp only [Set.mem_ofPred_eq, innerFeasible, h, e]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext r; have hr := congr_fun h2 r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext r; have hr := congr_fun h2 r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith
  have hM1 := DualTwoStageRO.lagrange_duality_refined_slater
    φ h P.B e hφ hh ybar hybar_ineq hstrict hE
  rw [hfeas_set] at hM1
  change innerValue P x ζ = _ at hM1
  rw [hM1]
  -- Rewrite each (μ, w) term using M2 (inf_weighted_sum_eq_neg_inf_perspConj)
  have hterm : ∀ (μ : Fin m1 → ℝ) (hμ : 0 ≤ μ) (w : Fin m2 → ℝ),
      let v : Fin (m1 + 1) → ℝ := Fin.cons 1 μ
      let C : ℝ := ∑ i, v i * P.f i x + ∑ i : Fin m1, v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
        w ⬝ᵥ (P.A x *ᵥ ζ - P.b x)
      (⨅ y : Fin ny → ℝ, ((φ y + ∑ i, μ i * h i y + w ⬝ᵥ (P.B *ᵥ y - e) : ℝ) : EReal)) =
      ⨆ u ∈ {u : Fin (m1 + 1) → Fin ny → ℝ | ∑ i, u i = -(P.Bᵀ *ᵥ w)},
        ⨆ z ∈ {z : Fin (m1 + 1) → ℝ | ∀ i, perspConj (P.g i) (u i) (v i) ≤ (z i : EReal)},
          ((C - ∑ i, z i : ℝ) : EReal) := by
    intro μ hμ w v C
    have hv_nonneg : 0 ≤ v := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [v]
      · simpa [v] using hμ i'
    have hsplit : ∀ y : Fin ny → ℝ,
        φ y + ∑ i, μ i * h i y + w ⬝ᵥ (P.B *ᵥ y - e) =
        C + (∑ i : Fin (m1 + 1), v i * P.g i y - (-(P.Bᵀ *ᵥ w)) ⬝ᵥ y) := by
      intro y
      have hwB : w ⬝ᵥ (P.B *ᵥ y - e) = w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - (-(P.Bᵀ *ᵥ w)) ⬝ᵥ y := by
        have hsub : P.B *ᵥ y - e = P.B *ᵥ y + (P.A x *ᵥ ζ - P.b x) := by
          dsimp [e]; ext r; simp only [Pi.sub_apply, Pi.add_apply]; ring
        rw [hsub, dotProduct_add]
        have htrans : w ⬝ᵥ (P.B *ᵥ y) = -((-(P.Bᵀ *ᵥ w)) ⬝ᵥ y) := by
          rw [neg_dotProduct, neg_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        linarith
      rw [hwB]
      dsimp [φ, h, C]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [v, Fin.cons_zero, Fin.cons_succ, one_mul, mul_add, Finset.sum_add_distrib]
      ring
    simp_rw [hsplit, EReal.coe_add]
    rw [← ereal_coe_add_iInf C]
    rw [DualTwoStageRO.inf_weighted_sum_eq_neg_inf_perspConj P.g hg v hv_nonneg (-(P.Bᵀ *ᵥ w))]
    rw [ereal_neg_iInf']
    simp_rw [ereal_neg_iInf']
    rw [ereal_coe_add_iSup C]
    refine iSup_congr fun u => ?_
    rw [ereal_coe_add_iSup C]
    refine iSup_congr fun _ => ?_
    -- Show (C : EReal) + -(∑ i, perspConj ...) = ⨆ z ∈ {...}, ↑(C - ∑ i, z i)
    by_cases htop : ∃ i0 : Fin (m1 + 1), perspConj (P.g i0) (u i0) (v i0) = ⊤
    · have hsum_top : ∑ i : Fin (m1 + 1), perspConj (P.g i) (u i) (v i) = ⊤ :=
        sum_eq_top_of_mem_top Finset.univ _ (fun i _ => perspConj_ne_bot' _ _ _)
          (let ⟨i0, hi0⟩ := htop; ⟨i0, Finset.mem_univ i0, hi0⟩)
      rw [hsum_top, EReal.neg_top]
      have hcb : (C : EReal) + ⊥ = ⊥ := by simp
      rw [hcb]
      symm
      rw [eq_bot_iff]
      refine iSup₂_le fun z hz => ?_
      obtain ⟨i0, hi0⟩ := htop
      have hle := hz i0
      rw [hi0] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top (z i0)))
    · push Not at htop
      have hcoe : ∀ i, ∃ r : ℝ, perspConj (P.g i) (u i) (v i) = (r : EReal) := by
        intro i
        cases hp : perspConj (P.g i) (u i) (v i) with
        | bot => exact absurd hp (perspConj_ne_bot' _ _ _)
        | top => exact absurd hp (htop i)
        | coe r => exact ⟨r, rfl⟩
      choose r hr using hcoe
      have hsum_r : ∑ i : Fin (m1 + 1), perspConj (P.g i) (u i) (v i) = ((∑ i, r i : ℝ) : EReal) := by
        rw [ereal_coe_sum']
        exact Finset.sum_congr rfl fun i _ => hr i
      rw [hsum_r, ← EReal.coe_neg, ← EReal.coe_add]
      refine le_antisymm ?_ ?_
      · refine le_trans ?_ (le_iSup₂_of_le r (fun i => by rw [hr i]) le_rfl)
        rw [EReal.coe_le_coe_iff]; linarith
      · refine iSup₂_le fun z hz => ?_
        rw [EReal.coe_le_coe_iff]
        have hle : ∑ i, r i ≤ ∑ i, z i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hzi := hz i
          rw [hr i, EReal.coe_le_coe_iff] at hzi
          exact hzi
        linarith
  -- Now match the nested suprema with ⨆ q ∈ dualSet P
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ => iSup_le fun w => ?_
    rw [hterm μ hμ w]
    refine iSup₂_le fun u hu => iSup₂_le fun z hz => ?_
    let q : DualPoint ny m1 m2 := ⟨u, Fin.cons 1 μ, w, z⟩
    have hq : q ∈ dualSet P := by
      refine ⟨?_, by simp [q], hz, hu⟩
      intro i
      refine Fin.cases (by simp [q]) (fun i' => by simpa [q] using hμ i') i
    exact le_iSup₂_of_le q hq le_rfl
  · refine iSup₂_le fun q hq => ?_
    obtain ⟨hv_nonneg, hv0, hz, hu⟩ := hq
    let μ : Fin m1 → ℝ := fun i => q.v i.succ
    have hμ : 0 ≤ μ := fun i => hv_nonneg i.succ
    have hv_eq : Fin.cons 1 μ = q.v := by
      ext i
      refine Fin.cases ?_ (fun i' => by simp [μ]) i
      simp [hv0]
    refine le_trans ?_ (le_iSup₂_of_le μ hμ (le_iSup_of_le q.w le_rfl))
    rw [hterm μ hμ q.w]
    refine le_iSup₂_of_le q.u hu ?_
    have hz' : ∀ i, perspConj (P.g i) (q.u i) ((Fin.cons (1 : ℝ) μ : Fin (m1 + 1) → ℝ) i) ≤ (q.z i : EReal) := by
      rw [hv_eq]; exact hz
    refine le_iSup₂_of_le q.z hz' ?_
    simp only [hv_eq]
    exact le_rfl
