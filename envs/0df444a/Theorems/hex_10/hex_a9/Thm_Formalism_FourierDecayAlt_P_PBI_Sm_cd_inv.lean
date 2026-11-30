-- Prove2me | Theorems.hex_10.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_inv
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:21.353081+00:00
-- url     : https://prove2.me/theorems/10a9054c-6657-5654-a7fa-ae96cf2a2515
-- title:
--   Sm: cd inv
-- statement:
--   The Sm construction uses the cd inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L22-L23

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

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_inv {f : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) (h0 : f x ≠ 0) :
    ContDiffAt ℝ ∞' (fun y => (f y)⁻¹) x := by sorry
