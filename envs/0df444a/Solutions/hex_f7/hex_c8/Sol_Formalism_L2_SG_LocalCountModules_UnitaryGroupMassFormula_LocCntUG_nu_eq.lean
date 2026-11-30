-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.nu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:49.442782+00:00
-- url     : https://prove2.me/submissions/58b5015b-a25b-4330-b4b0-4226b755ffa6

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_72.hex_cd.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_nu_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f₁ f₁' f₂ f₂' : Fin (r + 1) → V) (T' : F) (hF₁' : Formalism.MainNotions.ThinScalesBound.FrameK H f₁' T')
    (hF₂' : Formalism.MainNotions.ThinScalesBound.FrameK H f₂' T') (hD₁ : IsUnit (H.Dl f₁ f₁' (r + 1))) (hD₂ : IsUnit (H.Dl f₂ f₂' (r + 1)))
    (hrel : H.Dl f₁ f₁' r * H.Dl f₂ f₂' (r + 1) = H.Dl f₂ f₂' r * H.Dl f₁ f₁' (r + 1)) :
    H.h (omP H f₁ f₁') (omP H f₁ f₁') = H.h (omP H f₂ f₂') (omP H f₂ f₂') := by
  have e₁ := nu_mul H f₁ f₁' T' hF₁' hD₁
  have e₂ := nu_mul H f₂ f₂' T' hF₂' hD₂
  have crel : M.L.cj (H.Dl f₁ f₁' r) * M.L.cj (H.Dl f₂ f₂' (r + 1)) =
      M.L.cj (H.Dl f₂ f₂' r) * M.L.cj (H.Dl f₁ f₁' (r + 1)) := by
    rw [← map_mul, ← map_mul, hrel]
  have hN : IsUnit ((H.Dl f₁ f₁' (r + 1) * M.L.cj (H.Dl f₁ f₁' (r + 1))) *
      (H.Dl f₂ f₂' (r + 1) * M.L.cj (H.Dl f₂ f₂' (r + 1)))) :=
    (hD₁.mul (hD₁.map M.L.cj)).mul (hD₂.mul (hD₂.map M.L.cj))
  apply hN.mul_right_cancel
  linear_combination (H.Dl f₂ f₂' (r + 1) * M.L.cj (H.Dl f₂ f₂' (r + 1))) * e₁ -
    (H.Dl f₁ f₁' (r + 1) * M.L.cj (H.Dl f₁ f₁' (r + 1))) * e₂ -
    algebraMap F E T' * (M.L.cj (H.Dl f₁ f₁' r) * M.L.cj (H.Dl f₂ f₂' (r + 1))) * hrel -
    algebraMap F E T' * (H.Dl f₂ f₂' r * H.Dl f₁ f₁' (r + 1)) * crel
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
