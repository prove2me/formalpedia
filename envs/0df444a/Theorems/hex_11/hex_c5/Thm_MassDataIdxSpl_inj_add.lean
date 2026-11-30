-- Prove2me | Theorems.hex_11.hex_c5.Thm_MassDataIdxSpl_inj_add
-- name    : MassDataIdxSpl.inj_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:51:37.242102+00:00
-- url     : https://prove2.me/theorems/11c5538c-dacb-4ddd-a4b9-7461d69e00a4
-- title:
--   Mass Data Idx Spl: inj add
-- statement:
--   The Mass Data Idx Spl construction uses the inj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FstMemSpan.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FstMemSpan.lean#L48-L51

import Mathlib
import Definitions.hex_98.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FstMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSpl
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (θ : T ≃ₐ[K] K × K) {n : Type}

theorem MassDataIdxSpl.inj_add (v : n → T) : inj1 θ (pr1 θ v) + inj2 θ (pr2 θ v) = v := by sorry
