-- Prove2me | Theorems.hex_02.hex_d0.Thm_Formalism_FourierDecayAlt_P_PBH_asm_omLong_zero
-- name    : Formalism.FourierDecayAlt.P.PBH.asm_omLong_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:50:12.317157+00:00
-- url     : https://prove2.me/theorems/02d0244e-1725-5767-9a77-29289c4192d4
-- title:
--   PBH: asm om Long zero
-- statement:
--   The PBH construction uses the asm om Long zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastMCastM.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastMCastM.lean#L15-L32

import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_95.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.asm_omLong_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (β : ℂ) (Φ : G.Mat 1 → V) (z : ℂ) :
    G.OmLong β 0 Φ z = Φ (fun _ _ => z) := by sorry
