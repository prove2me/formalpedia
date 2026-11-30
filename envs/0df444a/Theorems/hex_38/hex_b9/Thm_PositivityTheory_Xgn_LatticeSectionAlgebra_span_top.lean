-- Prove2me | Theorems.hex_38.hex_b9.Thm_PositivityTheory_Xgn_LatticeSectionAlgebra_span_top
-- name    : PositivityTheory.Xgn.LatticeSectionAlgebra.span_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:54.348196+00:00
-- url     : https://prove2.me/theorems/38b97bd0-b78f-58d1-9dda-86a3225667aa
-- title:
--   Lattice Section Algebra: span top
-- statement:
--   The Lattice Section Algebra construction uses the span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LatticeSectionAlgebra.lean#L69-L71

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeSectionAlgebra

theorem PositivityTheory.Xgn.LatticeSectionAlgebra.span_top {Ω : Type} [Field Ω] {r : ℕ} (f : Fin r → (Fin r → Ω))
    (hf : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = ⊤ := by sorry
