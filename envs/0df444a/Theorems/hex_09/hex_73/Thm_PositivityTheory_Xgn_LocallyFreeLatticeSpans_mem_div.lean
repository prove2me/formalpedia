-- Prove2me | Theorems.hex_09.hex_73.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_mem_div
-- name    : PositivityTheory.Xgn.LocallyFreeLatticeSpans.mem_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:51.164567+00:00
-- url     : https://prove2.me/theorems/097367d0-1b7e-5f9c-ab7e-36c35565fcb9
-- title:
--   Locally Free Lattice Spans: mem div
-- statement:
--   The Locally Free Lattice Spans construction uses the mem div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L22-L22

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]

theorem PositivityTheory.Xgn.LocallyFreeLatticeSpans.mem_div (c : Ω) (L : AddSubgroup V) (v : V) : v ∈ divLat c L ↔ c • v ∈ L := by sorry
