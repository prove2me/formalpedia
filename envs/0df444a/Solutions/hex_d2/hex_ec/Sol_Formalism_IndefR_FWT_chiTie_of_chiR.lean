-- Prove2me | solution 1 for Formalism.IndefR.FWT.chiTie_of_chiR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:13:13.47063+00:00
-- url     : https://prove2.me/submissions/b9add7e6-5e9f-4317-8331-999fe51c97e2

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D)
variable [Algebra T.Q.c.F D.what₂.LL]
variable (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace Formalism.IndefR.FWT
theorem _root_.solution (ha : AlgTie T) (hp : T.Q.PinField) (h : ChiR T R) : ChiTie T R := fun i => by
  have e := res_embLL T ha hp
  have h1 := (h i D.what₂.embLL (e ▸ T.toCore.good_σ₀ : GoodEmb T.Q.c (res T D.what₂.embLL))).2.2.2.2 rfl
  exact (congrArg (T.chiW ((i : ℕ) + 1)) e).symm.trans h1
end Formalism.IndefR.FWT
