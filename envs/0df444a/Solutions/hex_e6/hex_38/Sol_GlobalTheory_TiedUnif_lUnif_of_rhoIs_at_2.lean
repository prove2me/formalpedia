-- Prove2me | solution 2 for GlobalTheory.TiedUnif.lUnif_of_rhoIs_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:30.030258+00:00
-- url     : https://prove2.me/submissions/38ab1226-a91e-4de0-9ede-e12bed529c3f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_46.hex_15.Thm_GlobalTheory_TiedUnif_injective_of_indep
import Theorems.hex_b7.hex_71.Thm_GlobalTheory_TiedUnif_indep_span_of_tie
import Theorems.hex_d8.hex_e9.Thm_GlobalTheory_TiedUnif_exists_rhoIs_all
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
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
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (t : FWTie T R κ v₀) (he : R.models_HW) (hc : R.grp_chiW) (hb : BarTie t) (hu : JUnif T R κ v₀)
    (hg : GeoAct T R κ v₀)
    (h0 : ∀ i, ∃ σ, RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ) : R.LUnif := by
  intro i σ
  refine ⟨(indep_span_of_tie t he hb hu i σ).1, (indep_span_of_tie t he hb hu i σ).2, ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_rhoIs_all t he hc hb hu hg i
  obtain ⟨σ₁, h1⟩ := h0 i
  have e : (R.FW i).ρ = ρ := RhoIs.unique
    (injective_of_indep (W := fun σ => (R.HW i σ).H) _ (indep_span_of_tie t he hb hu i σ₁).1) (he i σ₁).1 h1 (hρ σ₁)
  have h2 := hρ σ
  rw [← e] at h2
  exact h2
end GlobalTheory.TiedUnif
