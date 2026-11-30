-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.continuous_yH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:02:32.210698+00:00
-- url     : https://prove2.me/submissions/63510bd7-3839-40e4-98cc-57776e6a9179

import Mathlib
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnipotentRadicalActionFormula
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModTop
import Definitions.hex_4f.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCHeisC
import Theorems.hex_a5.hex_c9.Thm_PI_LevelKSplit_W_NCH_continuous_pWpR
import Theorems.hex_da.hex_62.Thm_PI_VolSemiDirect_W_Md_continuous_linear_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  [TopologicalSpace R] [IsTopologicalRing R] [IsTopologicalRing (R ⊗[F] E)]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} (P : Frame E M r) (T : F)
namespace PI.LevelKSplit.W.NCH
theorem _root_.solution : Continuous (PI.LevelKSplit.W.NC.yH R σ J P) := by
  refine continuous_pi fun a => ?_
  exact (continuous_pWpR P).comp (PI.VolSemiDirect.W.Md.continuous_linear_action _ σ J (hg := continuous_id) (hv := continuous_const))
end PI.LevelKSplit.W.NCH
