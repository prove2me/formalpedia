-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat.preliminary_of_scalar_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:53:31.535303+00:00
-- url     : https://prove2.me/submissions/f7c02efb-ec20-4b28-a35e-1943e14f1165

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Formalism.IndefR.Links.RealDat
variable {R : RealDat D A Ks} {F : Face D A}
namespace Formalism.IndefR.Links.RealDat
theorem _root_.solution (h : R.Pre1 F) (kap lam) : (R.upd6 kap lam).Pre1 F :=
  ⟨⟨h.1.lev, h.1.red_R, h.1.red_L, h.1.levels, h.1.record, ⟨h.1.fam.tie, h.1.fam.Sb, h.1.fam.roots, h.1.fam.pl_onto, h.1.fam.degR, h.1.fam.degL, h.1.fam.muVal, h.1.fam.etaVal⟩, h.1.inf, h.1.vpos, h.1.cX, h.1.cV, h.1.prX, h.1.order, h.1.std⟩,
    ⟨h.2.inf, h.2.vpos, h.2.cX, h.2.cV, h.2.prX, h.2.HX, h.2.HV, h.2.HE, h.2.HW, h.2.gE, h.2.gW, h.2.jX, h.2.jV, h.2.νY, h.2.νY', h.2.ν0, h.2.νX, h.2.νV, h.2.νW, h.2.BV, h.2.order⟩⟩
end Formalism.IndefR.Links.RealDat
