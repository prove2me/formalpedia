-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.levIs_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:23:49.368752+00:00
-- url     : https://prove2.me/submissions/2de509a4-66bd-49c3-95a5-59f1c5ae91de

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj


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
set_option linter.style.haveILetI false
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A}
omit [Field Ks] [NumberField Ks] iK
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution {L : Links.LevCh a.D T} {μ0 : T} (h : L.Is μ0) : (levCh b L).Is μ0 := by
  constructor
  case mu0 => exact (by with_unfolding_all exact (h.mu0 :))
  case eta => exact (by with_unfolding_all exact (h.eta :))
  case xi => exact (by with_unfolding_all exact (h.xi :))
  case xi_inj => exact (by with_unfolding_all exact (h.xi_inj :))
  case xi_base => exact (by with_unfolding_all exact (h.xi_base :))
  case xi_fin => exact (by with_unfolding_all exact (h.xi_fin :))
  case xi_triv => exact (by with_unfolding_all exact (h.xi_triv :))
  case xi_tame => exact (by with_unfolding_all exact (h.xi_tame :))
  case Pg => exact (by with_unfolding_all exact (h.Pg :))
  case Q_pl => exact (by with_unfolding_all exact (h.Q_pl :))
  case Q_off => exact (by with_unfolding_all exact (h.Q_off :))
  case Q_de => exact (by with_unfolding_all exact (h.Q_de :))
  case Q_ram => exact (by with_unfolding_all exact (h.Q_ram :))
  case chi => exact (by with_unfolding_all exact (h.chi :))
  case xiR => exact (by with_unfolding_all exact (h.xiR :))
  case βY => exact (by with_unfolding_all exact (h.βY :))
  case βX => exact (by with_unfolding_all exact (h.βX :))
  case βV => exact (by with_unfolding_all exact (h.βV :))
  case βW => exact (by with_unfolding_all exact (h.βW :))
end GlobalTheory.Mem.R3.Tr
