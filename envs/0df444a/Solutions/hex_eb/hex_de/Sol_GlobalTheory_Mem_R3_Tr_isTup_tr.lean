-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.isTup_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:24:37.997048+00:00
-- url     : https://prove2.me/submissions/5d75e2dd-f2cb-44a7-accc-fe4b6079c374

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_1b.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (R : RealDat3 a.D A Ks) (F : Face3 a.D A)
variable {R F}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (h : R.IsTup) : letI := alg b iK; (real3 b R).IsTup := by
  letI := alg b iK
  constructor
  case mu_off => exact (by with_unfolding_all exact (h.mu_off :))
  case mu_used => exact (by with_unfolding_all exact (h.mu_used :))
  case mu_ne => exact (by with_unfolding_all exact (h.mu_ne :))
  case mu_conj => exact (by with_unfolding_all exact (h.mu_conj :))
  case mu_on => exact (by with_unfolding_all exact (h.mu_on :))
end GlobalTheory.Mem.R3.Tr
