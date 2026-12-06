-- Prove2me | Theorems.hex_3e.hex_4c.Thm_PositivityTheory_Rg_Rs_InfinitesimalCharacterAscent_spehExp_rev
-- name    : PositivityTheory.Rg.Rs.InfinitesimalCharacterAscent.spehExp_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:11:23.012126+00:00
-- url     : https://prove2.me/theorems/3e4c77d8-90ad-5799-8915-4d77cd33efa6
-- title:
--   Infinitesimal Character Ascent: speh Exp rev
-- statement:
--   The Infinitesimal Character Ascent construction uses the speh Exp rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PInfAsc.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PInfAsc.lean#L13-L18

import Definitions.hex_6e.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ExistsHasInfCharGL
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_1b.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PInfAsc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.SpehInfChar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.InfinitesimalCharacterAscent

theorem PositivityTheory.Rg.Rs.InfinitesimalCharacterAscent.spehExp_rev (d : ℕ) (i : Fin d) : spehExp d i.rev = -spehExp d i := by sorry
