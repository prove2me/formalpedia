-- Prove2me | solution 1 for GlobalTheory.VolIdent.vol_nu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:42:44.56822+00:00
-- url     : https://prove2.me/submissions/12953e5a-9f26-475f-8ba0-b650542bbf85

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Definitions.hex_b1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolIntegrableOnIff
import Theorems.hex_03.hex_b2.Thm_GlobalTheory_FunObjModel_isAt_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory GlobalTheory.VolIdent
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolIdent
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {t : T} (M M' : Vol G)
    (hM : M.Is t) (hM' : M'.Is t) : ∀ X : Node, X.InRange D.R.m → M.ν X = M'.ν X :=
  fun X hX => GlobalTheory.FunObjModel.isAt_unique (hM.vtx X hX) (hM'.vtx X hX)
end GlobalTheory.VolIdent
