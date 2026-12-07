-- Prove2me | solution 1 for GlobalTheory.T.boundary_potential_section_atlas
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:02.409823+00:00
-- url     : https://prove2.me/submissions/e8d0ea0c-a301-4831-9fdf-ecfb77016b45

import Mathlib
import Definitions.hex_3e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlas
import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlasStatement
import Theorems.hex_89.hex_b0.Thm_GlobalTheory_SNCCompBound_component_term_bounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas (n + 1) Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∀ (k : Fin r) (Ck : FinHolAtlas n (W k)), HoloMap Ck B Subtype.val →
    GlobalTheory.SNCComp.IsSNCAtlas B μ (Fin.cons L Λ) (Fin.cons s σ) W e k Ck →
    1 ≤ e 0 k → (∀ i : Fin m, e i.succ k = 0) →
    ∃ C : ℝ, ∀ (R : ℕ) (T : Fin n → LocPot Y),
      (∀ i, T i = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T i = α.pullback μ hμ.1) →
        -C ≤ mInt Ck (fun i => (T i).pullback Subtype.val continuous_subtype_val) (fun y => w R (μ y.1)) := by
  first | exact @GlobalTheory.SNCCompBound.component_term_bounded | exact GlobalTheory.SNCCompBound.component_term_bounded | (intros; apply GlobalTheory.SNCCompBound.component_term_bounded <;> assumption)
