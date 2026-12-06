-- Prove2me | solution 1 for GlobalTheory.TiedUnif.exists_rhoIs_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:23.902977+00:00
-- url     : https://prove2.me/submissions/4ff7c2ab-7d37-40c6-b42f-762b2c5067b3

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_38.hex_88.Thm_GlobalTheory_TiedUnif_chi_eq_chiTop
import Theorems.hex_ca.hex_84.Thm_GlobalTheory_TiedUnif_equiv_smul
import Theorems.hex_ca.hex_6f.Thm_GlobalTheory_TiedUnif_exists_ext_action
import Theorems.hex_53.hex_90.Thm_GlobalTheory_TiedUnif_exists_jK_eq_smul
import Theorems.hex_55.hex_aa.Thm_GlobalTheory_TiedUnif_jK_apply
import Theorems.hex_ab.hex_5a.Thm_GlobalTheory_TiedUnif_rhoIs_of_form
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (t : FWTie T R κ v₀) (he : R.models_HW) (hc : R.grp_chiW) (hb : BarTie t) (hu : JUnif T R κ v₀)
    (hg : GeoAct T R κ v₀) (i : Fin D.R.m) :
    ∃ ρ, ∀ σ, RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi ρ := by
  obtain ⟨ρC, hρ⟩ := hg i
  obtain ⟨ρ, h1⟩ := exists_ext_action (C := Cu T κ i) (R.FW i) (t.ks i) (t.e i) ρC
  refine ⟨ρ, fun σ => rhoIs_of_form (C := Cu T κ i) (R.FW i) (t.ks i) (t.e i) σ (R.HW i σ).e (actW R i σ) (R.FW i).chi ρ
    fun g f => ?_⟩
  obtain ⟨s, -, h⟩ := exists_jK_eq_smul t he hb hu i σ
  have h2 := hρ.1 σ g f
  rw [← chi_eq_chiTop hc i] at h2
  have h3 := (congrArg ((R.FW i).j σ) (h1 g f)).trans ((jK_apply t i σ (ρC g f)).symm.trans (h (ρC g f)))
  have h4 := (jK_apply t i σ f).symm.trans (h f)
  have h5 := equiv_smul (R.HW i σ).e (actW R i σ g) h3 h4 h2
  exact h5
