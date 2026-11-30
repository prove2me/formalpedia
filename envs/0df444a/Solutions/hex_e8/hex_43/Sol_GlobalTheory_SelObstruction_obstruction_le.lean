-- Prove2me | solution 1 for GlobalTheory.SelObstruction.obstruction_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:11.751005+00:00
-- url     : https://prove2.me/submissions/26b96eb5-431f-4886-925f-cfae1a46f6c2

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_10.hex_47.Thm_GlobalTheory_SelObstruction_card_quot_le
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_SelObstruction_exists_obstruction
import Theorems.hex_9c.hex_6c.Thm_GlobalTheory_SelObstruction_card_sel
import Theorems.hex_13.hex_ef.Thm_GlobalTheory_SelObstruction_exists_descent
import Theorems.hex_64.hex_21.Thm_GlobalTheory_SelObstruction_inf_injective
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_SelObstruction_inf_mem_iff
import Theorems.hex_fd.hex_78.Thm_GlobalTheory_SelObstruction_exists_inf
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_SelObstruction_finite_above
import Theorems.hex_bf.hex_c8.Thm_GlobalTheory_SelObstruction_finprod_above
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_SelFun_selMaps_res_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
open Formalism.GaloisCohomology
variable {F Ω : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (l : ℕ) [Fact l.Prime] {Λ M' M M'' : Type} [CommRing Λ]
  [AddCommGroup M'] [Module Λ M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module Λ M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module Λ M''] [TopologicalSpace M''] [DiscreteTopology M'']
namespace GlobalTheory.SelObstruction
theorem _root_.solution (hPT : PoitouTateTotallyComplex) (hLF : LocalFiniteness) (hLE : LocalEulerChar)
    (hGF : GlobalFiniteness) (hGE : GlobalEulerChar) [Finite M'] (A : Places F Ω)
    (Sig : Set (HeightOneSpectrum (𝓞 F))) (hSig : Sig.Finite)
    (ρ' : Representation Λ (G F Ω) M') (ρ : Representation Λ (G F Ω) M) (ρ'' : Representation Λ (G F Ω) M'')
    (u : M' →ₗ[Λ] M) (w : M →ₗ[Λ] M'') (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hw : ∀ g m, w (ρ g m) = ρ'' g (w m))
    (hinj : Function.Injective u) (hex : Function.Exact u w) (hsurj : Function.Surjective w)
    (hc' : ContAction ρ') (hc : ContAction ρ) (hc'' : ContAction ρ'')
    (hur : ∀ v, v ∉ placesOver F l → v ∉ Sig → ∀ B : ValuationSubring Ω, IsPlaceOver B v → ∀ σ ∈ Ine (F := F) B,
      ∀ m, ρ σ m = m)
    (hl : ∀ m : M', l • m = 0) (h0 : H0 ρ' = ⊥)
    (hd : ∀ (C : Type) [AddCommGroup C] (φ : M' →+ C), (∀ g h m, φ (ρ' g (ρ' h m)) = φ (ρ' h (ρ' g m))) → φ = 0)
    (L' : ∀ v, Submodule Λ (H1 (ρ'.comp (Dec (F := F) (A.1 v)).subtype)))
    (L : ∀ v, Submodule Λ (H1 (ρ.comp (Dec (F := F) (A.1 v)).subtype)))
    (L'' : ∀ v, Submodule Λ (H1 (ρ''.comp (Dec (F := F) (A.1 v)).subtype)))
    (hL : ∀ v, ∀ x ∈ L' v, mapH1 (ρ'.comp (Dec (F := F) (A.1 v)).subtype) (ρ.comp (Dec (F := F) (A.1 v)).subtype) u
      continuous_of_discreteTopology (fun g m => hu g.1 m) x ∈ L v)
    (hL' : ∀ v, ∀ y ∈ L'' v, ∃ x ∈ L v, mapH1 (ρ.comp (Dec (F := F) (A.1 v)).subtype)
      (ρ''.comp (Dec (F := F) (A.1 v)).subtype) w continuous_of_discreteTopology (fun g m => hw g.1 m) x = y)
    (hcount : ∏ᶠ v ∈ placesOver F l, Nat.card (L' v) =
      (∏ᶠ v ∈ placesOver F l, Nat.card (H0 (ρ'.comp (Dec (F := F) (A.1 v)).subtype))) *
        Nat.card M' ^ InfinitePlace.nrComplexPlaces F) :
    Finite (SelAll ρ' A (bkCond ρ' A l Sig L')) ∧
      Finite (↥(SelAll ρ'' A (bkCond ρ'' A l Sig L'')) ⧸ ((SelAll ρ A (bkCond ρ A l Sig L)).map
        (mapH1 ρ ρ'' w continuous_of_discreteTopology hw)).comap (SelAll ρ'' A (bkCond ρ'' A l Sig L'')).subtype) ∧
      Nat.card (↥(SelAll ρ'' A (bkCond ρ'' A l Sig L'')) ⧸ ((SelAll ρ A (bkCond ρ A l Sig L)).map
        (mapH1 ρ ρ'' w continuous_of_discreteTopology hw)).comap (SelAll ρ'' A (bkCond ρ'' A l Sig L'')).subtype) ≤
        Nat.card (SelAll ρ' A (bkCond ρ' A l Sig L')) := by
  haveI : Fintype (Ab F l) := (finite_above (F := F) l).fintype
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ S ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal ∨ v ∈ Sig :=
    ⟨((finite_above (F := F) l).union hSig).toFinset, fun v => Set.Finite.mem_toFinset _⟩
  have hur' : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 F))), ∀ B : ValuationSubring Ω, IsPlaceOver B v →
      ∀ σ ∈ Ine (F := F) B, ∀ m, ρ σ m = m :=
    fun v hv => hur v (fun h => hv ((hS v).2 (.inl h))) fun h => hv ((hS v).2 (.inr h))
  obtain ⟨ρ', kc', rfl⟩ := exists_descent S ρ' hc' fun v hv B hB σ hσ m => hinj (by rw [hu, hur' v hv B hB σ hσ])
  obtain ⟨ρ'', kc'', rfl⟩ := exists_descent S ρ'' hc'' fun v hv B hB σ hσ m => by
    obtain ⟨m, rfl⟩ := hsurj m
    rw [← hw, hur' v hv B hB σ hσ]
  obtain ⟨ρ, kc, rfl⟩ := exists_descent S ρ hc hur'
  have hs : Function.Surjective (toGS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) := QuotientGroup.mk_surjective
  have huS : ∀ g m, u (ρ' g m) = ρ g (u m) := hs.forall.2 hu
  have hwS : ∀ g m, w (ρ g m) = ρ'' g (w m) := hs.forall.2 hw
  rw [finprod_above, finprod_above] at hcount
  obtain ⟨f1, f2, f3, e⟩ := card_sel l S A hPT hLF hLE hGF hGE ρ' hl (fun v hv => (hS v).2 (.inl hv)) kc'
    (eq_bot_iff.2 fun m hm => h0.le fun g => hm _)
    (fun C _ φ hφ => hd C φ fun g h m => hφ _ _ m) (fun v => L' v.1) hcount
  obtain ⟨f, hf⟩ := exists_obstruction huS hwS hinj hex hsurj kc (locAb l S A) (continuous_locAb l S A)
    (fun v => L' v.1) (fun v => L v.1) (fun v => L'' v.1) (fun v => hL v.1) (fun v => hL' v.1)
  have fin : Finite (SelAll (ρ'.comp (toGS Ω _)) A (bkCond (ρ'.comp (toGS Ω _)) A l Sig L')) := by
    choose s hs using exists_inf l A hS ρ' L' kc'
    exact Finite.of_injective (fun x => (s x.1 x.2).1) fun x y h =>
      Subtype.ext ((hs x.1 x.2).symm.trans ((congrArg _ h).trans (hs y.1 y.2)))
  choose s hs using exists_inf l A hS ρ'' L'' kc''
  obtain ⟨q1, q2⟩ := card_quot_le (((SelAll (ρ.comp (toGS Ω _)) A (bkCond (ρ.comp (toGS Ω _)) A l Sig L)).map
    (mapH1 _ _ w continuous_of_discreteTopology hw)).comap
      (SelAll (ρ''.comp (toGS Ω _)) A (bkCond (ρ''.comp (toGS Ω _)) A l Sig L'')).subtype)
    (fun x => f (s x.1 x.2)) fun x x' h => by
      obtain ⟨a, ha, ea⟩ := hf _ _ h
      refine ⟨_, (inf_mem_iff l A hS ρ L a).2 ha, ?_⟩
      refine (selMaps_res_map ρ ρ'' w continuous_of_discreteTopology hwS _ _ a).symm.trans ?_
      rw [ea, map_sub, hs, hs]
      rfl
  refine ⟨fin, q1, q2.trans ?_⟩
  rw [Nat.card_prod, ← e]
  exact Nat.card_le_card_of_injective (fun x => ⟨_, (inf_mem_iff l A hS ρ' L' x.1).2 x.2⟩) fun x y h =>
    Subtype.ext (inf_injective ρ' (congrArg Subtype.val h))
end GlobalTheory.SelObstruction
