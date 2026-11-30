-- Prove2me | Theorems.hex_12.hex_ee.Thm_PositivityTheory_Xgn_JordanBasis_span_eq_top
-- name    : PositivityTheory.Xgn.JordanBasis.span_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:37:51.917089+00:00
-- url     : https://prove2.me/theorems/12ee4de0-7711-41af-9a75-b330cd9d0b3b
-- title:
--   Jordan Basis: span eq top
-- statement:
--   The Jordan Basis construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/JordanBasisNilpotent.lean#L36-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/JordanBasisNilpotent.lean#L36-L99

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JordanBasis

theorem PositivityTheory.Xgn.JordanBasis.span_eq_top {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    (π : Module.End k W) (e r : ℕ) (hπ : π ^ e = 0) (x : Fin r → W)
    (hx : ∀ v : W, ∃ a ∈ Submodule.span k (Set.range x), ∃ u : W, v = a + π u) :
    Submodule.span k (Set.range fun q : Fin r × Fin e => (π ^ (q.2 : ℕ)) (x q.1)) = ⊤ := by sorry
