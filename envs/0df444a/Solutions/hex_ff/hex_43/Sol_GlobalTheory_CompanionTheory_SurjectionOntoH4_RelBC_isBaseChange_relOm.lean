-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.isBaseChange_relOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:16.145135+00:00
-- url     : https://prove2.me/submissions/a8963307-d7fd-4841-9e20-0429ae630013

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_isBaseChange_core
import Theorems.hex_7e.hex_c5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_relOm_le_span
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_TopForm_isBaseChange_exteriorPower
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {K P Q R₀ R : Type} [CommRing K] [CommRing P] [CommRing Q] [CommRing R₀] [CommRing R]
    [Algebra K R₀] [Algebra K R] [Algebra P Q] [Algebra P R₀] [Algebra P R] [Algebra Q R] [IsScalarTower P Q R]
    [Algebra.Etale P Q] (θ : R₀ →ₐ[K] R) (hθ : ∀ p, θ (algebraMap P R₀ p) = algebraMap P R p)
    (f : R₀ →ₗ[P] R) (hf : ∀ x, f x = θ x) (hb : IsBaseChange Q f)
    (I₀ : Ideal R₀) (J : Ideal R) (hJ : J ≤ Ideal.span (θ '' (I₀ : Set R₀))) (a : ℕ)
    {V : Type} [AddCommGroup V] [Module P V] [Module Q V] [IsScalarTower P Q V] (j : V →+ Om K R a)
    (hj : Function.Injective j) (hq : ∀ (q : Q) v, j (q • v) = algebraMap Q R q • j v)
    (hr : ∀ v, j v ∈ relOm K J a) (g : relOm K I₀ a →ₗ[P] V)
    (hg : ∀ x, j (g x) = omMap θ a (x : Om K R₀ a)) : IsBaseChange Q g := by
  letI : Algebra R₀ R := θ.toRingHom.toAlgebra
  haveI : IsScalarTower K R₀ R := .of_algHom θ
  haveI : IsScalarTower P R₀ R := .of_algebraMap_eq fun p => (hθ p).symm
  haveI hpo : Algebra.IsPushout P Q R₀ R := ⟨by
    have e : (IsScalarTower.toAlgHom P R₀ R).toLinearMap = f := LinearMap.ext fun x => (hf x).symm
    rw [e]
    exact hb⟩
  haveI : Algebra.IsPushout P R₀ Q R := Algebra.IsPushout.symm hpo
  haveI : Algebra.FormallyEtale R₀ R := Algebra.FormallyEtale.of_equiv (Algebra.IsPushout.equiv P R₀ Q R)
  have h1 := KaehlerDifferential.isBaseChange_of_formallyEtale K R₀ R
  have hD : ∀ ω : Ω[R⁄K], ω ∈ Submodule.span R (Set.range fun h => KaehlerDifferential.D K R (θ h)) := by
    intro ω
    induction ω using h1.inductionOn with
    | zero => exact Submodule.zero_mem _
    | smul s n h => exact Submodule.smul_mem _ s h
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul m =>
      have hm : m ∈ (⊤ : Submodule R₀ Ω[R₀⁄K]) := trivial
      rw [← KaehlerDifferential.span_range_derivation] at hm
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        rw [KaehlerDifferential.map_D]
        exact Submodule.subset_span ⟨y, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [map_smul, ← algebraMap_smul R c]
        exact Submodule.smul_mem _ _ hx
  have h2 := GlobalTheory.TopForm.isBaseChange_exteriorPower h1 a
  have he : ∀ ω : Om K R₀ a, GlobalTheory.exteriorPowerMapOver R a (KaehlerDifferential.map K K R₀ R) ω = omMap θ a ω := by
    intro ω
    have hs : ω ∈ (⊤ : Submodule R₀ (Om K R₀ a)) := trivial
    rw [← exteriorPower.ιMulti_span] at hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [GlobalTheory.exteriorPowerMapOver_ιMulti, omMap_ιMulti]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx =>
      rw [map_smul, omMap_smul, hx]
      exact (algebraMap_smul R c _).symm
  refine isBaseChange_core (R₀ := R₀) (R := R) _ h2 ((relOm K I₀ a).subtype.restrictScalars P) Subtype.val_injective
    (fun c x => ⟨c • x, rfl⟩) g j hj hq (fun x => by rw [hg]; exact (he _).symm) fun v => ?_
  have h3 := relOm_le_span θ hD I₀ J hJ a (hr v)
  have hfun : (fun x : relOm K I₀ a => omMap θ a (x : Om K R₀ a)) =
      fun x : relOm K I₀ a => GlobalTheory.exteriorPowerMapOver R a (KaehlerDifferential.map K K R₀ R) (x : Om K R₀ a) :=
    funext fun x => (he _).symm
  rw [hfun] at h3
  exact h3
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
