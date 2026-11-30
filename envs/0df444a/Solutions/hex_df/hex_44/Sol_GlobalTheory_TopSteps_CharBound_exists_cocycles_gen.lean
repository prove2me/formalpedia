-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharBound.exists_cocycles_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:09:02.804116+00:00
-- url     : https://prove2.me/submissions/b368d76b-4cd0-45de-8e76-d93e2b02cb0f

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocycleNegCharPowerMemCoboundariesStatement
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLineAdmissibleCocyclesNotIndependentStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfIndepMod
import Theorems.hex_ea.hex_ce.Thm_GlobalTheory_TopSteps_CharBound_exists_ext_Ea
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_TopSteps_CharBound_linearIndependent_of_indepMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharBound
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n r : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
    (D : TopData n r) (Γ : GalData G Qp LL O) {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.TopSteps.CharBound
theorem _root_.solution (hs : Function.Surjective (algebraMap O k))
    (hk : ∀ x, algebraMap O k x = 0 ↔ Γ.lam ∣ x) {l : ℕ} {R : RingPG k l} {F : DFun R n G} (M : ModTh F D)
    (hM : ∀ (A : Ob k G) (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N)
        (e : N ≃ₗ[O] (Fin A.m → k)), Admissible PD emb Γ D.t D.Ut π →
        (∀ σ x, e (twistRep π Γ.χ₁⁻¹ σ x) = A.ρ σ (e x)) → ∃ L, M.Model A L)
    {V : Type} [AddCommGroup V] [Module O V] (W : Representation O G V) {X : Type} [AddCommGroup X] [Module O X]
    (hX : ∀ x : X, Γ.lam ^ 1 • x = 0) (A : Ob k G) (q : (V ⊗[O] X) ≃ₗ[O] (Fin A.m → k))
    (hq : ∀ g x, q (twCoef W Γ.χ₁ X g x) = A.ρ g (q x))
    {s : ℕ} (x : Fin s → H1 (twCoef W Γ.χ₁ X) ⊤)
    (hx : ∀ a, x a ∈ admAt PD emb Γ D.t D.Ut W X 1 hX) (hi : IndepMod Γ.lam x) :
    ∃ z : Fin s → G → Fin A.m → k, (∀ a, z a ∈ M.twistedModelAdmissibleCocycles A) ∧
      LinearIndependent k (fun a => (cob A).mkQ (z a)) := by
  choose z hz hadm using hx
  obtain rfl : x = fun a => Submodule.Quotient.mk (z a) := funext fun a => (hz a).symm
  refine ⟨fun a g => q ((z a : G → V ⊗[O] X) g), fun a => ?_,
    linearIndependent_of_indepMod _ hs hk A q hq z hi⟩
  obtain ⟨E, e, hE, he⟩ := exists_ext_Ea W Γ.χ₁ hX hs (fun y => by rw [pow_one]; exact hk y) (z a) A q hq
  obtain ⟨L, hL⟩ := hM E _ _ e (hadm a) he
  exact ⟨E, L, hE, hL⟩
end GlobalTheory.TopSteps.CharBound
