-- Prove2me | Theorems.hex_29.hex_64.Thm_DiscreteGroups_sglob_LConvGenM_conj_colU
-- name    : DiscreteGroups.sglob.LConvGenM.conj_colU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:03:15.993442+00:00
-- url     : https://prove2.me/theorems/2964f415-7cba-58b0-9059-ad15ac012367
-- title:
--   LConv Gen M: conj col U
-- statement:
--   The LConv Gen M construction uses the conj col U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L18-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L18-L50

import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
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

theorem DiscreteGroups.sglob.LConvGenM.conj_colU (j : ℕ) (hj : j < n) (x : GL (Fin n) k) (hx : TopLeft j (x : Matrix (Fin n) (Fin n) k))
    (hy : TopLeft j ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) (c : Fin n → k) :
    x⁻¹ * colU j c * x = colU j (colMul j ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) c) := by sorry
