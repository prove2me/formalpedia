-- Prove2me | Theorems.hex_45.hex_8b.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_SS_le
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.norm_SS_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:38.868444+00:00
-- url     : https://prove2.me/theorems/458ba3bd-7f8c-56c3-9933-0c7c8faa00df
-- title:
--   Smooth Extension Closed Set: norm SS le
-- statement:
--   The Smooth Extension Closed Set construction uses the norm SS le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L211-L214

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.norm_SS_le (p : B.SS k r) (c : ℝ) (h1 : B.gN (Matrix.of p.1.1) ≤ c) (h2 : B.gN (Matrix.of p.1.2) ≤ c)
    (h3 : B.gN (Matrix.of p.2.1) ≤ c) (h4 : B.gN (Matrix.of p.2.2) ≤ c) : ‖p‖ ≤ c := by sorry
