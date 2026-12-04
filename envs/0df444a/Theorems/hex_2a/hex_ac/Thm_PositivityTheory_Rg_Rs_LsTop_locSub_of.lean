-- Prove2me | Theorems.hex_2a.hex_ac.Thm_PositivityTheory_Rg_Rs_LsTop_locSub_of
-- name    : PositivityTheory.Rg.Rs.LsTop.locSub_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:06.262139+00:00
-- url     : https://prove2.me/theorems/2aac2edc-ad8c-551c-94fa-b6034e5d8632
-- title:
--   Ls Top: loc Sub of
-- statement:
--   The Ls Top construction uses the loc Sub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LocSubOf.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LocSubOf.lean#L88-L96

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_87.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_PiTensorTwistTprod
import Definitions.hex_68.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LocSubOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.PRep GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.LsTop
open PositivityTheory.RSHS.LS

theorem PositivityTheory.Rg.Rs.LsTop.locSub_of (hR : RestrictAtPoint) (hP : ExistsProj) (hF : FrobRecip) : LocSub := by sorry
