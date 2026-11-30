-- Prove2me | Theorems.hex_39.hex_c3.Thm_DiscreteGroups_sglob_LConvGenM_dotj_colMul
-- name    : DiscreteGroups.sglob.LConvGenM.dotj_colMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:53:53.31414+00:00
-- url     : https://prove2.me/theorems/39c34e16-2000-5c0a-8492-4488fd1f8c48
-- title:
--   LConv Gen M: dotj col Mul
-- statement:
--   The LConv Gen M construction uses the dotj col Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EntriesOfMemUnipRad.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EntriesOfMemUnipRad.lean#L75-L90

import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenM.dotj_colMul (j : ℕ) (ξ c : Fin n → k) (Y : Matrix (Fin n) (Fin n) k) :
    dotj j ξ (colMul j Y c) = dotj j (rowMul j ξ Y) c := by sorry
