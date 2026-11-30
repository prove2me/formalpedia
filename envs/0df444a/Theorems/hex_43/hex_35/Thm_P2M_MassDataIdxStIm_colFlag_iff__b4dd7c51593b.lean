-- Prove2me | Theorems.hex_43.hex_35.Thm_P2M_MassDataIdxStIm_colFlag_iff__b4dd7c51593b
-- name    : P2M_MassDataIdxStIm_colFlag_iff__b4dd7c51593b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:41.275511+00:00
-- url     : https://prove2.me/theorems/43356fe2-b04c-576a-81ae-6cebc15fb68b
-- title:
--   P2 M Mass Data Idx St Im col Flag iff  b4dd7c51593b: P2 M Mass Data Idx St Im col Flag iff  b4dd7c51593b
-- statement:
--   The P2 M Mass Data Idx St Im col Flag iff  b4dd7c51593b construction uses the P2 M Mass Data Idx St Im col Flag iff  b4dd7c51593b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSpanSingle.lean#L48-L64

import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Definitions.hex_86.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {K : Type} [Field K] {r k : ℕ}

theorem P2M_MassDataIdxStIm_colFlag_iff__b4dd7c51593b (m : Matrix (Idx r k) (Idx r k) K) :
    ColFlag m ↔ ∀ b : Fin (r + 1), ∀ i, (∀ a, a < b → i ≠ pe a) →
      m i (pe b) = if i = pe b then 1 else 0 := by sorry

alias «MassDataIdxStIm».«colFlag_iff'» := P2M_MassDataIdxStIm_colFlag_iff__b4dd7c51593b
