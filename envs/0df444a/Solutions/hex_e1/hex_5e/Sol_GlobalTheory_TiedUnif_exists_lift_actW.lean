-- Prove2me | solution 1 for GlobalTheory.TiedUnif.exists_lift_actW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:32.11968+00:00
-- url     : https://prove2.me/submissions/34813964-afab-4359-bab8-f0ca5d5c2af0

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_TiedUnif_levChi_flag_datWp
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
theorem solution (he : R.models_HW) (hw : R.models_gW) {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ}
    (hn : ¬ Subsingleton (R.HW i σ).H) (g : G) :
    ∃ k, IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k ∧
      ∀ (x : MMap (R.MW i σ)) v h, actW R i σ g x v h = x v (h * k) := by
  by_cases hk : ∃ k, IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k
  · refine ⟨hk.choose, hk.choose_spec, fun x v h => ?_⟩
    show actG0 (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) (x v) h = _
    unfold actG0
    rw [dif_pos hk]
    simp only [levChi_flag_datWp, inv_one, one_mul]
  · refine absurd (subsingleton_of_forall_eq 0 fun x => ?_) hn
    have h1 : (R.HW i σ).e (R.gW i σ g (R.gW i σ g⁻¹ x)) = 0 := by
      rw [hw]
      refine MultilinearMap.ext fun v => ?_
      show actG0 (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) _ = 0
      exact dif_neg hk
    rw [Representation.self_inv_apply] at h1
    exact (he i σ).1 (h1.trans (map_zero _).symm)
