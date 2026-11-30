-- Prove2me | Theorems.hex_29.hex_34.Thm_GlobalTheory_SepReal_LogNearPf_hsn_J_conj
-- name    : GlobalTheory.SepReal.LogNearPf.hsn_J_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:16:11.446725+00:00
-- url     : https://prove2.me/theorems/2934cf40-551e-552b-95b2-ecfe3f513c0a
-- title:
--   Log Near Pf: hsn J conj
-- statement:
--   The Log Near Pf construction uses the hsn J conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean#L185-L190

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.LogNearPf
open NormedSpace GlobalTheory.MatLog

theorem GlobalTheory.SepReal.LogNearPf.hsn_J_conj {m : ℕ} (ε : Fin m → Bool) (A : Mat m) : hsn (Jm ε * Aᴴ * Jm ε) = hsn A := by sorry
