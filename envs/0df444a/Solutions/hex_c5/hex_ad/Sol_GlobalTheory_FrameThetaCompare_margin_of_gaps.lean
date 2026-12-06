-- Prove2me | solution 1 for GlobalTheory.FrameThetaCompare.margin_of_gaps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:46.035233+00:00
-- url     : https://prove2.me/submissions/4d21daee-6579-41a5-936b-a6b1bbc3b27b

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_8d.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantFamilyNorms
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_CurvatureFamilyNorm
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BorelDiagNeZero
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound
import Theorems.hex_fd.hex_fc.Thm_GlobalTheory_CurvMargin_curv_and_margin
import Theorems.hex_2d.hex_de.Thm_GlobalTheory_FrameMeasureClosed_kapGG_holds
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_LeviTransfer_levi_transfer
import Theorems.hex_82.hex_6c.Thm_GlobalTheory_LeviZero_levi_phla_zero
import Theorems.hex_c4.hex_53.Thm_GlobalTheory_NormFactor_nfac_transform
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.CurvatureFamilyNorm
open GlobalTheory GlobalTheory.FrameThetaCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) (hp : 0 < X.p0) (la : Wt X.Ψ r) (m : ℝ)
    (hgap : ∀ τ a b, IsGap X a b → la τ b ≤ la τ a)
    (hpair : ∀ τ (a b : Fin r), (a : ℕ) = 0 → (b : ℕ) + 1 = r → m ≤ (la τ b : ℝ) - la τ a)
    {x0 : Frame X.Ψ r} (ho : IsOrth X x0) {z : V (nd X)} (hz : z ∈ OmF X x0)
    (ξ : Fin (nd X) → ℂ) : m * omRh X x0 z ξ ≤ curv X x0 la z ξ := by
  have mono : ∀ τ (k : ℕ) (i j : Fin r), (j : ℕ) = i + k → ((j : ℕ) < X.p0 ∨ X.p0 ≤ (i : ℕ)) →
      la τ j ≤ la τ i := by
    intro τ k
    induction k with
    | zero => intro i j h _; rw [show j = i from Fin.ext h]
    | succ k ih =>
      intro i j h h'
      have hl : (i : ℕ) + k < r := by have := j.isLt; omega
      exact (hgap τ ⟨i + k, hl⟩ j ⟨h, by omega⟩).trans (ih i ⟨i + k, hl⟩ rfl (by simp only; omega))
  refine (CurvMargin.curv_and_margin GlobalTheory.LeviZero.levi_phla_zero
    (LeviTransfer.levi_transfer GlobalTheory.FrameMeasureClosed.kapGG_holds
      GlobalTheory.NormFactor.nfac_transform)).2 r X la m
    (fun τ i j hij hj => mono τ (j - i) i j (by have : (i : ℕ) ≤ j := hij; omega) (Or.inl hj))
    (fun τ i j hi hij => mono τ (j - i) i j (by have : (i : ℕ) ≤ j := hij; omega) (Or.inr hi))
    (fun τ i j hi hj => ?_) x0 ho z hz ξ
  have hr : 0 < r := i.pos
  have h1 := mono τ i ⟨0, hr⟩ i (by simp) (Or.inl hi)
  have h2 := mono τ (r - 1 - j) j ⟨r - 1, by omega⟩ (by have := j.isLt; simp only; omega) (Or.inr hj)
  have h3 := hpair τ ⟨0, hr⟩ ⟨r - 1, by omega⟩ rfl (by simp only; omega)
  have h1' : (la τ i : ℝ) ≤ la τ ⟨0, hr⟩ := by exact_mod_cast h1
  have h2' : (la τ ⟨r - 1, by omega⟩ : ℝ) ≤ la τ j := by exact_mod_cast h2
  linarith
