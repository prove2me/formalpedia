-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.finTypRep_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:24:26.767595+00:00
-- url     : https://prove2.me/submissions/d67b4919-5269-4c1f-9cf8-554eb22bc18e

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open Formalism.IndefR.RecTie GlobalTheory.RealGeo
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {S S' : Set (Formalism.L2.NG.FinTyp E n)} (e : S = S')
    (σ : Formalism.L2.Col.FinTypCls S) :
    Formalism.L2.Col.finTypRep S σ = Formalism.L2.Col.finTypRep S' (cast (congrArg Formalism.L2.Col.FinTypCls e) σ) := by
  subst e
  rfl
end GlobalTheory.Mem.R3.Tr
