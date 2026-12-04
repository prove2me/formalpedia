-- Prove2me | Theorems.hex_43.hex_36.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_isOpen_dom__57a58aee5343
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_isOpen_dom__57a58aee5343
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:49:43.208091+00:00
-- url     : https://prove2.me/theorems/433612bf-cf87-53a3-a0ee-ea443a3d3a3a
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf is Open dom  57a58aee5343: P2 M Positivity Theory Rg Sw HSt Hol TPf is Open dom  57a58aee5343
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf is Open dom  57a58aee5343 construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf is Open dom  57a58aee5343 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ContinuousQuad.lean#L54-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ContinuousQuad.lean#L54-L78

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_isOpen_dom__57a58aee5343 : IsOpen (Dom n) := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«isOpen_dom'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_isOpen_dom__57a58aee5343
