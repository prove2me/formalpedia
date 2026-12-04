-- Prove2me | solution 1 for Formalism.IndefR.FWT.rhoB_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:29.118943+00:00
-- url     : https://prove2.me/submissions/f314325c-3283-487b-8cf8-392607830997

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
variable {G : Type} [Group G] {WL : Type} [AddCommGroup WL] [Module L WL]
namespace Formalism.IndefR.FWT
theorem _root_.solution (b : Basis (Fin n) K C) (ρC : G →* (C →ₗ[K] C)) (g : G) (f : C) :
    rhoB L b ρC g (crd L b f) = crd L b (ρC g f) := by
  funext k
  show ((LinearMap.toMatrix b b (ρC g)).map (algebraMap K L)).mulVec (algebraMap K L ∘ b.repr f) k = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix_mulVec_repr, crd_apply]
end Formalism.IndefR.FWT
