-- Prove2me | solution 1 for Formalism.IndefR.FWT.rho_formsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:07.059279+00:00
-- url     : https://prove2.me/submissions/55d52144-b423-41a3-b316-29355c3f1127

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_be.hex_bb.Thm_Formalism_IndefR_FWT_extB_injective
import Theorems.hex_ba.hex_a2.Thm_Formalism_IndefR_FWT_rhoOr_spec
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_83.hex_21.Thm_Formalism_IndefR_FWT_indep_bOr
import Theorems.hex_0f.hex_45.Thm_Formalism_IndefR_FWT_rhoIs_jL
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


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
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
namespace Formalism.IndefR.FWT
theorem _root_.solution (hu : JUnif T R κ v₀) (he : R.models_HW) {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m)
    {ρC : G →* (Cu T κ i →ₗ[T.Q.c.F] Cu T κ i)} (h : IsGeoAct T R κ v₀ i ρC) :
    (formsN T R κ v₀ i m).ρ = rhoB D.what₂.LL hb.some ρC :=
  RhoIs.unique (extB_injective _ (indep_bOr T R κ v₀ hu hb _)) (he i _).1
    (rhoOr_spec ⟨_, rhoIs_jL T R κ v₀ hb h _⟩) (rhoIs_jL T R κ v₀ hb h _)
end Formalism.IndefR.FWT
