-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.pi_avg_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:47.578382+00:00
-- url     : https://prove2.me/submissions/c6998e41-5c2c-4ece-a99d-e4761a155b92

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace PASAux
set_option linter.unusedSectionVars false

variable {U : Type} [Fintype U] [DecidableEq U] {Inp : Type} [MeasurableSpace Inp]

/-- the law of the pair `(σ_u, x_u)` -/
noncomputable def lam (κ : U → Bool → Measure Inp) (u : U) : Measure (Bool × Inp) :=
  (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true))

lemma lam_apply (κ : U → Bool → Measure Inp) (u : U) {s : Set (Bool × Inp)} (hs : MeasurableSet s) :
    lam κ u s = ∑ b : Bool, 2⁻¹ * κ u b {x | (b, x) ∈ s} := by
  simp only [lam, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
  simp only [Fintype.sum_bool, mul_add]
  rw [add_comm]; rfl

lemma lam_prob (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b)) (u : U) :
    IsProbabilityMeasure (lam κ u) := by
  constructor
  rw [lam_apply κ u MeasurableSet.univ]
  simp only [Set.mem_univ, Set.ofPred_true, measure_univ, mul_one, Fintype.sum_bool]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- embedding of inputs with bits -/
def emb (σ : U → Bool) (x : U → Inp) : U → Bool × Inp := fun u => (σ u, x u)

lemma measurable_emb (σ : U → Bool) : Measurable (emb (Inp := Inp) σ) :=
  measurable_pi_lambda _ fun u => measurable_const.prodMk (measurable_pi_apply u)

/-- the joint law equals the uniform mixture -/
lemma pi_lam_eq (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b)) :
    Measure.pi (lam κ) = ∑ σ : U → Bool, (Fintype.card (U → Bool) : ℝ≥0∞)⁻¹ •
      (Measure.pi fun u => κ u (σ u)).map (emb σ) := by
  have := fun u => lam_prob κ hκ u
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hpre : ∀ σ : U → Bool, emb σ ⁻¹' Set.univ.pi s = Set.univ.pi (fun u => {x | (σ u, x) ∈ s u}) := by
    intro σ; ext x; simp [emb]
  simp_rw [Measure.smul_apply, Measure.map_apply (measurable_emb _) (MeasurableSet.univ_pi hs), hpre]
  have hmeas : ∀ σ : U → Bool, ∀ u, MeasurableSet {x : Inp | (σ u, x) ∈ s u} :=
    fun σ u => measurable_prodMk_left (hs u)
  simp_rw [Measure.pi_pi, fun u => lam_apply κ u (hs u)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, smul_eq_mul]
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, ENNReal.inv_pow]
  norm_num

end PASAux

open PASAux in
theorem solution {U : Type} [Fintype U] [DecidableEq U] {Inp Tp : Type} [MeasurableSpace Inp]
    [MeasurableSpace Tp] (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b))
    (ρ : Measure Tp) [IsProbabilityMeasure ρ] (A : U → Prop) [DecidablePred A]
    (f : ((U → Bool) × (U → Inp)) × Tp → ℝ≥0∞) (hf : Measurable f) :
    (Fintype.card (U → Bool) : ℝ≥0∞)⁻¹ * ∑ σ : U → Bool,
        ∫⁻ xR, f ((σ, xR.1), xR.2) ∂((Measure.pi fun u => κ u (σ u)).prod ρ) =
      ∫⁻ s, ∫⁻ y, f ((fun u => if h : A u then (s.1 ⟨u, h⟩).1 else (y ⟨u, h⟩).1,
            fun u => if h : A u then (s.1 ⟨u, h⟩).2 else (y ⟨u, h⟩).2), s.2)
          ∂(Measure.pi fun u : {u // ¬ A u} =>
            (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true)))
        ∂((Measure.pi fun u : {u // A u} =>
            (2⁻¹ : ℝ≥0∞) • ((κ u false).map (Prod.mk false) + (κ u true).map (Prod.mk true))).prod ρ) := by
  have hlamP := fun u => lam_prob κ hκ u
  change _ = ∫⁻ s, ∫⁻ y, _ ∂(Measure.pi fun u : {u // ¬ A u} => lam κ u)
    ∂((Measure.pi fun u : {u // A u} => lam κ u).prod ρ)
  set Λin := Measure.pi fun u : {u // A u} => lam κ u
  set Λout := Measure.pi fun u : {u // ¬ A u} => lam κ u
  let split : (U → Bool × Inp) → (U → Bool) × (U → Inp) := fun z => (fun u => (z u).1, fun u => (z u).2)
  have hsplit : Measurable split :=
    (measurable_pi_lambda _ fun u => measurable_fst.comp (measurable_pi_apply u)).prodMk
      (measurable_pi_lambda _ fun u => measurable_snd.comp (measurable_pi_apply u))
  let G : (U → Bool) × (U → Inp) → ℝ≥0∞ := fun a => ∫⁻ R, f (a, R) ∂ρ
  have hG : Measurable G := hf.lintegral_prod_right'
  -- LHS
  have hL : (Fintype.card (U → Bool) : ℝ≥0∞)⁻¹ * ∑ σ : U → Bool,
        ∫⁻ xR, f ((σ, xR.1), xR.2) ∂((Measure.pi fun u => κ u (σ u)).prod ρ) =
      ∫⁻ z, G (split z) ∂(Measure.pi (lam κ)) := by
    rw [pi_lam_eq κ hκ, lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_smul_measure, lintegral_map (f := fun z => G (split z)) (hG.comp hsplit) (measurable_emb σ), smul_eq_mul]
    congr 1
    rw [lintegral_prod (f := fun xR : (U → Inp) × Tp => f ((σ, xR.1), xR.2))
      ((hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)]
    rfl
  rw [hL]
  -- RHS manipulations
  let F : (({u // A u} → Bool × Inp) × Tp) × ({u // ¬ A u} → Bool × Inp) → ℝ≥0∞ := fun q =>
    f ((fun u => if h : A u then (q.1.1 ⟨u, h⟩).1 else (q.2 ⟨u, h⟩).1,
            fun u => if h : A u then (q.1.1 ⟨u, h⟩).2 else (q.2 ⟨u, h⟩).2), q.1.2)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : U => Bool × Inp) A
  have hFe : ∀ q, F q = f (split (e.symm (q.1.1, q.2)), q.1.2) := by
    intro q
    simp only [F, split, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    congr 3 <;> funext u <;> split_ifs <;> rfl
  have hFm : Measurable F := by
    have : F = fun q => f (split (e.symm (q.1.1, q.2)), q.1.2) := funext hFe
    rw [this]
    exact hf.comp ((hsplit.comp (e.symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk (measurable_snd.comp measurable_fst))
  have hmp := (measurePreserving_piEquivPiSubtypeProd (lam κ) A).symm
  calc ∫⁻ z, G (split z) ∂(Measure.pi (lam κ))
      = ∫⁻ q, G (split (e.symm q)) ∂(Λin.prod Λout) := by
        exact (hmp.lintegral_comp (f := fun z => G (split z)) (hG.comp hsplit)).symm
    _ = ∫⁻ a, ∫⁻ y, ∫⁻ R, f (split (e.symm (a, y)), R) ∂ρ ∂Λout ∂Λin := by
        rw [lintegral_prod (f := fun q => G (split (e.symm q)))
          ((hG.comp (hsplit.comp e.symm.measurable)).aemeasurable)]
    _ = ∫⁻ a, ∫⁻ R, ∫⁻ y, f (split (e.symm (a, y)), R) ∂Λout ∂ρ ∂Λin := by
        refine lintegral_congr fun a => ?_
        exact lintegral_lintegral_swap ((hf.comp ((hsplit.comp (e.symm.measurable.comp
          (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)).aemeasurable)
    _ = ∫⁻ s, ∫⁻ y, F (s, y) ∂Λout ∂(Λin.prod ρ) := by
        rw [lintegral_prod _ (hFm.lintegral_prod_right').aemeasurable]
        refine lintegral_congr fun a => lintegral_congr fun R => lintegral_congr fun y => ?_
        rw [hFe]
