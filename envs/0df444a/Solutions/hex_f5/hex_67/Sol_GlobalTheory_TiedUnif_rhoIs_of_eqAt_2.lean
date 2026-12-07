-- Prove2me | solution 2 for GlobalTheory.TiedUnif.rhoIs_of_eqAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:09.059967+00:00
-- url     : https://prove2.me/submissions/03f7bfe0-98bf-488f-a876-34295cb0adca

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_4c.hex_2e.Thm_GlobalTheory_TiedUnif_jEvAt_of_nontrivial
import Theorems.hex_5b.hex_3f.Thm_GlobalTheory_TiedUnif_jEvBarAt_of_nontrivial
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_TiedUnif_evAt_jK
import Theorems.hex_65.hex_b7.Thm_GlobalTheory_TiedUnif_rhoIs_of_values
import Theorems.hex_35.hex_8c.Thm_GlobalTheory_TiedUnif_rhoIs_of_subsingleton
import Theorems.hex_c8.hex_fa.Thm_GlobalTheory_TiedUnif_phiC_equiv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm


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
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (t : FWTie T R κ v₀) (he : R.models_HW) (hw : R.models_gW) (hc : R.grp_chiW) (hb : BarTie t)
    (hr : RhoGeo t O) (hu : JUnif T R κ v₀) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ)
    (h1 : GoodEmb T.Q.c (res T σ) → ∀ hV, EqAt T R κ (O i) (res T σ) hV (T.cE ((i : ℕ) + 1) (res T σ)))
    (h2 : ¬ GoodEmb T.Q.c (res T σ) → ∀ hV, EqAt T R κ (O i) (resC T σ) hV (T.cE ((i : ℕ) + 1) (resC T σ))) :
    RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ := by
  by_cases hn : Subsingleton (R.HW i σ).H
  · exact rhoIs_of_subsingleton hn
  by_cases hσ : GoodEmb T.Q.c (res T σ)
  · obtain ⟨hV, h⟩ := jEvAt_of_nontrivial hu hσ hn
    refine rhoIs_of_values t he hw hr hn (t.hv₀ i σ).norm (φ := phiC T hV (wtA (κ i))) (evAt_jK t hσ h) fun g k hk f hf => ?_
    obtain ⟨h3, y, hy, h4⟩ := phiC_equiv hc (h1 hσ hV) g k hk f hf
    exact ⟨h3, fun h => by rw [hy]; exact h4 h⟩
  · obtain ⟨hV, h⟩ := jEvBarAt_of_nontrivial hu hσ hn
    obtain ⟨v, hv, h5⟩ := (hb i σ hσ hV).1 h
    refine rhoIs_of_values t he hw hr hn hv (φ := fun f g => starRingEnd ℂ (phiC T hV (wtA (κ i)) f g)) h5 fun g k hk f hf => ?_
    obtain ⟨h3, y, hy, h4⟩ := phiC_equiv hc (h2 hσ hV) g k hk f hf
    refine ⟨h3, fun h => ?_⟩
    show starRingEnd ℂ _ = _ * starRingEnd ℂ _
    rw [hy, h4, map_mul]
    exact congrArg (· * _) (Complex.conj_conj _)
end GlobalTheory.TiedUnif
