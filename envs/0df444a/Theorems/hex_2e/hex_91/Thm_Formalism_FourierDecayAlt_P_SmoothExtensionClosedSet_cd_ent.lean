-- Prove2me | Theorems.hex_2e.hex_91.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_cd_ent
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_ent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:20.540942+00:00
-- url     : https://prove2.me/theorems/2e911497-b48e-41b0-bee6-f36d72d37633
-- title:
--   Smooth Extension Closed Set: cd ent
-- statement:
--   The Smooth Extension Closed Set construction uses the cd ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L46-L47

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_ent {f : X → Mt k r} (hf : ContDiff ℝ n f) (i j : Fin (2 * r + k + 1)) :
    ContDiff ℝ n fun x => f x i j := by sorry
