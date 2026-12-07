-- Prove2me | solution 1 for GlobalTheory.T.thetaProjection_intertwines_levelLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:02.977808+00:00
-- url     : https://prove2.me/submissions/a3431538-7727-47f3-992d-2ddfbc09b0ec

import Mathlib
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLiftsStatement
import Theorems.hex_31.hex_96.Thm_GlobalTheory_ThetaProjEquiv_thG_intertwines_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ i t g κ, IsLevelLift (Vc D i) (R.βV i) (R.datVt i t) (R.eG g) κ → ∀ y y' : (R.HV i t).H, (∀ h, (R.HV i t).e y' h = (levChi _ (R.βV i) (flagL (R.datVt i t)) κ)⁻¹ • (R.HV i t).e y (h * (finHom _).rangeRestrict κ)) → R.thG i t y' = R.gW i (sg0 D A) g (R.thG i t y) := by
  first | exact @GlobalTheory.ThetaProjEquiv.thG_intertwines_core | exact GlobalTheory.ThetaProjEquiv.thG_intertwines_core | (intros; apply GlobalTheory.ThetaProjEquiv.thG_intertwines_core <;> assumption)
end _root_.GlobalTheory.T
