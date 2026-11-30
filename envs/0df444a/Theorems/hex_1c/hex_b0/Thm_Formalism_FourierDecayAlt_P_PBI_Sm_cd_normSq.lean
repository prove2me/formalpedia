-- Prove2me | Theorems.hex_1c.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_normSq
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_normSq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:08.930836+00:00
-- url     : https://prove2.me/theorems/1cb0668a-3ab9-52bc-8c71-4090b3432bf0
-- title:
--   Sm: cd norm Sq
-- statement:
--   The Sm construction uses the cd norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L29-L37

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_normSq {f : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => Complex.normSq (f y)) x := by sorry
