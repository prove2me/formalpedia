-- Prove2me | solution 1 for GlobalTheory.SummandDual.dual_of_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:35.37648+00:00
-- url     : https://prove2.me/submissions/07e6556e-26d8-4528-8979-eba93a0230f3

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualFamiliesContinuous
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_c0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankEqOfNondegenerate
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestriction
import Theorems.hex_ae.hex_aa.Thm_GlobalTheory_SummandDual_left_nondeg
import Theorems.hex_f8.hex_d4.Thm_GlobalTheory_SummandDual_right_nondeg
import Theorems.hex_dd.hex_4f.Thm_GlobalTheory_SummandDual_pr_equiv
import Theorems.hex_76.hex_38.Thm_GlobalTheory_SummandDual_ann_stable
import Theorems.hex_70.hex_57.Thm_GlobalTheory_SummandDual_finrank_eq_of_perfect
import Theorems.hex_96.hex_95.Thm_GlobalTheory_JumpDual_loc_cont
import Theorems.hex_9d.hex_86.Thm_GlobalTheory_JumpDual_loc_dual
import Theorems.hex_6d.hex_fc.Thm_GlobalTheory_Pass_FamCont_stepCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.SummandDual
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.SummandDual
theorem _root_.solution (D : D7) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (hr : GoodR D.nd i r)
    (Xs : Set (D.nd.X i)) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (X : GRep (Br.G D.nbr i w hw) ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) (Br.OLL D.nbr i w hw))
    (hX : IsSummandTw i w hw r Xs X) :
    ∃ (X' : GRep (Br.G D.nbr i w hw) ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) (Br.OLL D.nbr i w hw))
        (PX : X.V →ₗ[Br.LL D.nbr i w hw] X'.V →ₗ[Br.LL D.nbr i w hw] Br.LL D.nbr i w hw),
        IsDual1 (Br.PD D.loc D.nbr i w hw) X.ρ X'.ρ PX ∧
        IsSubFam (fun x : ↥Xs => Br.loc D.nbr i w hw (rDuO D.nd i r x)) X' := by
  obtain ⟨a, x, j, hjinj, hjeq, C, hC, hcompl⟩ := hX
  let Ms : ↥Xs → (Br.G D.nbr i w hw →* Matrix (Fin D.R.nV) (Fin D.R.nV) (Br.LL D.nbr i w hw)) :=
    fun y => Br.loc D.nbr i w hw (rDuO D.nd i r y)
  have hc : ∀ y v, Continuous fun g => (Ms y g).mulVec v := fun y v =>
    (GlobalTheory.JumpDual.loc_cont D i w hw _ (GlobalTheory.Pass.FamCont.stepCont D i r hr y).2).matrix_mulVec continuous_const
  let T : Fin a → (Br.G D.nbr i w hw →* Matrix (Fin D.R.nV) (Fin D.R.nV) (Br.LL D.nbr i w hw)) :=
    fun b => Br.loc D.nbr i w hw (rTwO D.nd i r (x b))
  let χ : Br.G D.nbr i w hw → Br.LL D.nbr i w hw := fun g =>
    ((cycLL (Br.PD D.loc D.nbr i w hw) (Br.LL D.nbr i w hw) g : (Br.LL D.nbr i w hw)ˣ) : Br.LL D.nbr i w hw)
  have hU : ∀ b g, Ms (x b) g = χ g • (T b g⁻¹).transpose := fun b g =>
    GlobalTheory.JumpDual.loc_dual D i w hw r (x b) g
  let A := GRep.sum (Qp := ℚ_[D.nd.l i]) (O := Br.OLL D.nbr i w hw) Ms hc x
  have hstab : ∀ g, ∀ u ∈ ann C, A.ρ g u ∈ ann C := fun g u hu =>
    ann_stable T (fun b => Ms (x b)) χ hU C hC g u hu
  let X' := A.sub (ann C) hstab
  let PX : X.V →ₗ[Br.LL D.nbr i w hw] X'.V →ₗ[Br.LL D.nbr i w hw] Br.LL D.nbr i w hw :=
    (pr (Br.LL D.nbr i w hw) a D.R.nV).compl₁₂ j (ann C).subtype
  have hPX : ∀ v (y : X'.V), PX v y = pr (Br.LL D.nbr i w hw) a D.R.nV (j v) ((ann C).subtype y) :=
    fun _ _ => rfl
  have h2 : ∀ v, (∀ y, PX v y = 0) → v = 0 := by
    intro v h
    apply hjinj
    rw [map_zero]
    exact left_nondeg (LinearMap.range j) C hcompl (j v) ⟨v, rfl⟩ fun u' hu' => h ⟨u', hu'⟩
  have h3 : ∀ y, (∀ v, PX v y = 0) → y = 0 := by
    intro y h
    apply Subtype.ext
    exact right_nondeg (LinearMap.range j) C hcompl y.1 y.2 (by
      rintro u ⟨v, rfl⟩
      exact h v)
  refine ⟨X', PX, ⟨fun g v y => ?_, h2, h3, finrank_eq_of_perfect PX h2 h3⟩, ?_⟩
  · rw [hPX, hPX, hjeq]
    exact pr_equiv T (fun b => Ms (x b)) χ hU g (j v) ((ann C).subtype y)
  · refine ⟨a, x, fun b => LinearMap.proj b ∘ₗ (ann C).subtype, fun b g v => rfl, fun v hv => ?_⟩
    exact Subtype.ext (funext hv)
end GlobalTheory.SummandDual
