-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inl_d27bc10e0513
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:14:21.240486+00:00
-- url     : https://prove2.me/submissions/3d11b505-347c-4000-9d95-6cf603b2b4d0

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
theorem _root_.solution (P : Ideal (MRing (GlobalTheory κ))) (g : (Σ k, GlobalTheory (Fin (D + 1)) k) → MRing (GlobalTheory κ)) (p : Ix κ) :
    graphMap P g (X (aV D p.2)) = C (Ideal.Quotient.mk P (X p)) := by
  rw [graphMap, eval₂Hom_X']
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
