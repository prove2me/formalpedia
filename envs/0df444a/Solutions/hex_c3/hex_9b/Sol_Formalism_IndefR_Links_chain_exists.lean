-- Prove2me | solution 1 for Formalism.IndefR.Links.chain_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:19.950672+00:00
-- url     : https://prove2.me/submissions/6db8b12b-c1d0-4b1a-a5bc-b845225c0f66

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Theorems.hex_52.hex_d1.Thm_Formalism_IndefR_Links_RealDat_preliminary_of_vacuum_update
import Theorems.hex_bb.hex_7f.Thm_Formalism_IndefR_Links_exists_cond
import Theorems.hex_e2.hex_a8.Thm_Formalism_IndefR_Links_th_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Links
theorem _root_.solution (hI : ItExists D A Ks F) (hO : IoChainExists D A Ks F) (hG : GoodLands D A Ks F) (R : RealDat D A Ks)
    (h : R.Pre1 F) (hK : R.KerY) : ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.IsChain ∧ R'.FullY := by
  obtain ⟨h1, ItX, hX⟩ := hI R h hK
  choose ItY hY using fun k => exists_cond (R.ItY k) (h1 k)
  let R1 := R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX R.ioY R.ioX R.Th
  have p1 : R1.Pre1 F := RealDat.preliminary_of_vacuum_update h _ _ _ _ _ _ _ _ _ _ _
  have k1 : R1.KerY := hK
  have o1 := hO R1 p1 k1 (fun t k hk => hY k hk t) hX
  choose ioY hioY using fun t k => exists_cond (R1.ioY t k) ((o1 t).1 k)
  choose ioX hioX using fun t => (o1 t).2
  let R2 := R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX ioY ioX R.Th
  have p2 : R2.Pre1 F := RealDat.preliminary_of_vacuum_update h _ _ _ _ _ _ _ _ _ _ _
  choose Th hTh using th_exists hG R2 p2
  refine ⟨R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX ioY ioX Th, RealDat.preliminary_of_vacuum_update h _ _ _ _ _ _ _ _ _ _ _,
    ⟨fun t k hk => (hK.1.1 t k hk).datum, fun t => (hK.1.2 t).datum, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2,
      fun t k hk => hY k hk t, hX, fun t k hk => hioY t k (by omega), hioX, hTh⟩, hK.1⟩
end Formalism.IndefR.Links
