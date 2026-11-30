-- Prove2me | Theorems.hex_0e.hex_1a.Thm_P2M_Formalism_IndefR_flipTwoThree_cA_incA__08cd756038eb
-- name    : P2M_Formalism_IndefR_flipTwoThree_cA_incA__08cd756038eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:53.298671+00:00
-- url     : https://prove2.me/theorems/0e1af829-594b-5963-afcd-911bb3711f4d
-- title:
--   P2 M Formalism Indef R flip Two Three c A inc A  08cd756038eb: P2 M Formalism Indef R flip Two Three c A inc A  08cd756038eb
-- statement:
--   The P2 M Formalism Indef R flip Two Three c A inc A  08cd756038eb construction uses the P2 M Formalism Indef R flip Two Three c A inc A  08cd756038eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsGADet.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsGADet.lean#L23-L24

import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
import Definitions.hex_67.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_DeterminantProjection
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_75.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsGADet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField Formalism.IndefR.DeterminantProjection Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem P2M_Formalism_IndefR_flipTwoThree_cA_incA__08cd756038eb (a : D.host.E) : cA D (incA D a) = incA D (sigE D a) := by sorry

alias «Formalism».«IndefR».«flipTwoThree».«cA_incA'» := P2M_Formalism_IndefR_flipTwoThree_cA_incA__08cd756038eb
