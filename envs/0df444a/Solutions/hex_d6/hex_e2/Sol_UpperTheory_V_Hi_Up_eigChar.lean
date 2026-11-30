-- Prove2me | solution 1 for UpperTheory.V.Hi.Up.eigChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:42:58.809283+00:00
-- url     : https://prove2.me/submissions/71d42cf5-297b-4ac5-8f1c-4e4172adda9e

import Definitions.hex_82.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeCommRing
import Definitions.hex_b1.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeRestr
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeModel
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_9a.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_EigChar
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
namespace UpperTheory.V.Hi.Up
theorem _root_.solution {A M ι K E T : Type} [CommRing A] [AddCommGroup M] [Module A M] [Field K] [AddCommGroup E] [Module K E]
    (Y : Submodule A M) [Module.Finite A Y] [Module.Free A Y] (op : ι → Module.End A M)
    [CommRing T] [Algebra A T] (j : T →ₐ[A] Module.End A Y) (t : ι → T) (ht : ∀ i, Restr (j (t i)) (op i))
    (hgen : Algebra.adjoin A (Set.range t) = ⊤)
    (φ : A →+* K) (sp : M → E) (hadd : ∀ f ∈ Y, ∀ f' ∈ Y, sp (f + f') = sp f + sp f')
    (hsmul : ∀ f ∈ Y, ∀ b : A, sp (b • f) = φ b • sp f)
    (hind : ∀ (κ : Type) (b : Module.Basis κ A Y), LinearIndependent K fun i => sp (b i))
    (opC : ι → Module.End K E) (hop : ∀ i, ∀ f ∈ Y, sp (op i f) = opC i (sp f))
    (F : E) (hF : F ∈ Submodule.span K (sp '' Y)) (h0 : F ≠ 0) (μ : ι → K) (hμ : ∀ i, opC i F = μ i • F) :
    ∃ χ : T →+* K, (∀ b, χ (algebraMap A T b) = φ b) ∧ ∀ i, χ (t i) = μ i := by
  classical
  haveI : Nontrivial A := φ.domain_nontrivial
  let κ := Module.Free.ChooseBasisIndex A Y
  let b : Module.Basis κ A Y := Module.Free.chooseBasis A Y
  let s : Y →ₛₗ[φ] E :=
    { toFun := fun y => sp y
      map_add' := fun y y' => hadd _ y.2 _ y'.2
      map_smul' := fun c y => hsmul _ y.2 c }
  let L : (κ → K) →ₗ[K] E := Fintype.linearCombination K fun i => sp (b i)
  have hL : Function.Injective L := (hind κ b).fintypeLinearCombination_injective
  have hs : ∀ y : Y, sp y = L fun i => φ (b.repr y i) := by
    intro y
    have : s y = s (∑ i, b.repr y i • b i) := by rw [b.sum_repr]
    rw [map_sum] at this
    simp only [map_smulₛₗ] at this
    exact this
  obtain ⟨w, rfl⟩ : F ∈ LinearMap.range L := by
    refine (Submodule.span_le.2 ?_) hF
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hs ⟨y, hy⟩).symm⟩
  let ρ : T →+* Matrix κ κ K :=
    φ.mapMatrix.comp ((LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp j.toRingHom)
  have hρ : ∀ u i k, ρ u i k = φ (b.repr (j u (b k)) i) := fun u i k =>
    congrArg φ (LinearMap.toMatrixAlgEquiv_apply b (j u) i k)
  have hρt : ∀ i, ρ (t i) *ᵥ w = μ i • w := by
    intro i
    refine hL ?_
    rw [map_smul, ← hμ]
    have : L ∘ₗ Matrix.toLin' (ρ (t i)) = opC i ∘ₗ L := by
      refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
      have h1 : L (Pi.single k 1) = sp (b k) := by simp [L]
      rw [h1, ← hop i _ (b k).2, ← ht i, hs]
      congr 1
      funext i'
      exact hρ _ _ _
    exact LinearMap.congr_fun this w
  have hρa : ∀ a, ρ (algebraMap A T a) *ᵥ w = φ a • w := by
    intro a
    have : ρ (algebraMap A T a) = φ a • (1 : Matrix κ κ K) := by
      ext i k
      rw [hρ, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, b.repr_self]
      by_cases h : i = k
      · subst h; simp
      · simp [h, Finsupp.single_apply, Ne.symm h]
    rw [this, smul_mulVec, one_mulVec]
  have hall : ∀ u : T, ∃ c : K, ρ u *ᵥ w = c • w := by
    intro u
    have hu : u ∈ Algebra.adjoin A (Set.range t) := hgen ▸ Algebra.mem_top
    induction hu using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, hρt i⟩
    | algebraMap r => exact ⟨_, hρa r⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [map_add, add_mulVec, hc, hd, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c * d, by rw [map_mul, ← mulVec_mulVec, hd, mulVec_smul, hc, smul_smul, mul_comm]⟩
  choose χ hχ using hall
  have hw : w ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hu : ∀ u c, ρ u *ᵥ w = c • w → χ u = c := fun u c h => smul_left_injective K hw ((hχ u).symm.trans h)
  refine ⟨{ toFun := χ
            map_one' := hu _ _ (by simp)
            map_mul' := fun x y => hu _ _ (by rw [map_mul, ← mulVec_mulVec, hχ, mulVec_smul, hχ, smul_smul, mul_comm])
            map_zero' := hu _ _ (by simp)
            map_add' := fun x y => hu _ _ (by rw [map_add, add_mulVec, hχ, hχ, add_smul]) },
    fun a => hu _ _ (hρa a), fun i => hu _ _ (hρt i)⟩
end UpperTheory.V.Hi.Up
