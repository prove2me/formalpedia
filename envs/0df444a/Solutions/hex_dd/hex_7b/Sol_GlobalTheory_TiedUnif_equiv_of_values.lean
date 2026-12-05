-- Prove2me | solution 1 for GlobalTheory.TiedUnif.equiv_of_values
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:18:57.097434+00:00
-- url     : https://prove2.me/submissions/f25d7d3f-9c65-45e5-a815-aa5c8eb9688f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_a6.hex_59.Thm_GlobalTheory_TiedUnif_eq_of_eval_eq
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
theorem solution (he : R.models_HW) (hw : R.models_gW) {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} {v : (R.MW i σ).Vec}
    (hv : IsUnitV v) {g : G} {k : GA D (Wc D i)} (hk : ∀ (x : MMap (R.MW i σ)) v h, actW R i σ g x v h = x v (h * k))
    {x y : (R.HW i σ).H} {c : ℂ} (h : ∀ h, evAt R i σ v x h = c * evAt R i σ v y (h * k)) :
    (R.HW i σ).e x = c • actW R i σ g ((R.HW i σ).e y) := by
  have h2 : actW R i σ g ((R.HW i σ).e y) = (R.HW i σ).e (R.gW i σ g y) := (hw i σ g _).symm
  have h3 : x = c • R.gW i σ g y := by
    refine eq_of_eval_eq (R.HW i σ) _ (he i σ).2.2 hv (funext fun h' => ?_)
    have h4 : (R.HW i σ).e (c • R.gW i σ g y) = c • actW R i σ g ((R.HW i σ).e y) := by
      rw [h2]; exact (R.HW i σ).e.map_smul _ _
    rw [h4]
    exact (h h').trans (congrArg (c * ·) (hk _ v h').symm)
  rw [h2]
  exact (congrArg (R.HW i σ).e h3).trans ((R.HW i σ).e.map_smul _ _)
