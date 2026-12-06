-- Prove2me | Theorems.hex_40.hex_35.Thm_GlobalTheory_PrimIn_TiesA_of_dat
-- name    : GlobalTheory.PrimIn.TiesA.of_dat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:21:11.608844+00:00
-- url     : https://prove2.me/theorems/403515f6-11cc-5baa-90d6-8926098553a0
-- title:
--   Ties A: of dat
-- statement:
--   The Ties A construction uses the of dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OfDat.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OfDat.lean#L19-L27

import Mathlib
import Definitions.hex_9c.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlacesOfCondition
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodTypesOfTypesTrue
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfDat
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PrimIn
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {Tw : Top.TwDat X.B}
  {Wt : Set X.B.places.Pl}

theorem GlobalTheory.PrimIn.TiesA.of_dat (z : Dat X I hX Tw Wt)
    (ok : (famR X I hX (usedOf I Tw Wt) z.Xg z.tr).fam3.Ok3 1) (hex : z.R.toRealDat.ExAt)
    (host : Formalism.IndefR.Links.HostHyp X.toD7) (par : ∃ L : SizeData₂ X.toD7, Nonempty (ParameterChoice' X.toD7 L))
    (ty : GlobalTheory.Mem.Top.TypesTrue X.toD7.ntypes z.R.C.P z.R.C.W) (ser : SerClause X.toD7)
    (w1 : ∀ w, (z.R.toCx3 z.F).W1 z.F.cr (z.R.num z.F 0 0) w → w ∈ z.R.twPl)
    (nV : 8 * X.toD7.R.f * X.toD7.R.r + 4 ≤ X.toD7.R.nV) : TiesA z.R z.F := by sorry
