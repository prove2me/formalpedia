-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.eigSub_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:22.072623+00:00
-- url     : https://prove2.me/submissions/1871092e-4795-4dd2-ac4b-0e5032874664

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_d0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescends
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_FlatEig_exists_integral_leftInverse
import Theorems.hex_c2.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_FlatEig_mem_span_of_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (K C V A : Type) [Field K] [CharZero K] [Field C] [CharZero C] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra V K] [IsFractionRing V K] [CommRing A] [IsDomain A] [Algebra A C]
    (j : K →+* C) (g n : ℕ) (ρK : 𝓞 E →+* Module.End K (Fin g → K)) (ρC : 𝓞 E →+* Module.End C (Fin g → C))
    (σ : E →+* K) (b : Fin n → Fin g → K),
    (∀ a : K, a ∈ (algebraMap V K).range → j a ∈ (algebraMap A C).range) →
    (∀ (a : 𝓞 E) (x : Fin g → K), ρC a (fun i => j (x i)) = fun i => j (ρK a x i)) →
    LinearIndependent K b → Submodule.span V (Set.range b) = HT.eigSub ρK σ (stdLat V K g) →
    LinearIndependent C (fun i k => j (b i k)) ∧
      Submodule.span C (Set.range fun i k => j (b i k)) = HT.eigSp ρC (j.comp σ) ∧
      Submodule.span A (Set.range fun i k => j (b i k)) = HT.eigSub ρC (j.comp σ) (stdLat A C g) := by
  intro E _ _ K C V A _ _ _ _ _ _ _ _ _ _ _ _ j g n ρK ρC σ b hA hρ hb hsp
  have hsp' : Submodule.span V (Set.range b) =
      stdLat V K g ⊓ (HT.eigSp ρK σ).restrictScalars V := hsp
  obtain ⟨m, hm⟩ := exists_integral_leftInverse (HT.eigSp ρK σ) b hb hsp'
  have hbmem : ∀ i', b i' ∈ stdLat V K g ⊓ (HT.eigSp ρK σ).restrictScalars V := by
    intro i'
    rw [← hsp']
    exact Submodule.subset_span ⟨i', rfl⟩
  have hbE : ∀ (a : 𝓞 E) i', ρK a (b i') = σ (a : E) • b i' := by
    intro a i'
    have h : b i' ∈ ⨅ a : 𝓞 E, LinearMap.ker (ρK a - σ (a : E) • 1) :=
      (Submodule.mem_inf.1 (hbmem i')).2
    have h2 := (Submodule.mem_iInf _).1 h a
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at h2
    exact h2
  have hcoef : ∀ (c : Fin n → C) i,
      ∑ k, j (algebraMap V K (m i k)) * (∑ i', c i' • fun k => j (b i' k)) k = c i := by
    intro c i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ i', ∑ k, j (algebraMap V K (m i k)) * (c i' * j (b i' k)) =
        if i = i' then c i' else 0 := by
      intro i'
      have e3 : ∑ k, j (algebraMap V K (m i k)) * (c i' * j (b i' k)) =
          c i' * j (∑ k, algebraMap V K (m i k) * b i' k) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]
        ring
      rw [e3, hm i i']
      split_ifs <;> simp
    simp only [e2]
    simp
  have hli : LinearIndependent C (fun i k => j (b i k)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have hc' : ∑ i, c i • (fun k => j (b i k)) = 0 := hc
    rw [← hcoef c i, hc']
    simp
  have hspanC : Submodule.span C (Set.range fun i k => j (b i k)) = HT.eigSp ρC (j.comp σ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i', rfl⟩
      show (fun k => j (b i' k)) ∈ ⨅ a : 𝓞 E, LinearMap.ker (ρC a - (j.comp σ) (a : E) • 1)
      refine (Submodule.mem_iInf _).2 fun a => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hρ,
        hbE, sub_eq_zero]
      funext k
      simp [RingHom.comp_apply]
    · intro x hx
      have hxE : ∀ a : 𝓞 E, ρC a x = j (σ (a : E)) • x := by
        intro a
        have h : x ∈ ⨅ a : 𝓞 E, LinearMap.ker (ρC a - (j.comp σ) (a : E) • 1) := hx
        have h2 := (Submodule.mem_iInf _).1 h a
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          sub_eq_zero, RingHom.comp_apply] at h2
        exact h2
      letI : Algebra K C := j.toAlgebra
      let S : Submodule K C := Submodule.span K (Set.range x)
      haveI : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range x)
      let bS := Module.finBasis K S
      let c : Fin (Module.finrank K S) → C := fun t => (bS t : C)
      have hc : LinearIndependent K c := bS.linearIndependent.map' S.subtype S.ker_subtype
      let y : Fin (Module.finrank K S) → Fin g → K := fun t k =>
        bS.repr ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩ t
      have hxk : ∀ k, x k = ∑ t, j (y t k) * c t := by
        intro k
        have h := congrArg (fun s : S => (s : C)) (bS.sum_repr ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_smul_of_tower,
          Algebra.smul_def] at h
        exact h.symm
      have hxsum : x = ∑ t, c t • (fun k => j (y t k)) := by
        funext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hxk k]
        exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      have key : ∀ (a : 𝓞 E) k t, ρK a (y t) k - σ (a : E) * y t k = 0 := by
        intro a k
        refine Fintype.linearIndependent_iff.1 hc (fun t => ρK a (y t) k - σ (a : E) * y t k) ?_
        have h := congrFun (hxE a) k
        rw [hxsum, map_sum] at h
        simp only [map_smul, hρ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h
        calc ∑ t, (ρK a (y t) k - σ (a : E) * y t k) • c t
            = ∑ t, c t * j (ρK a (y t) k) - ∑ t, j (σ (a : E)) * (c t * j (y t k)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sub, map_mul]
              ring
          _ = 0 := by rw [h, sub_self]
      have hyE : ∀ t, y t ∈ HT.eigSp ρK σ := by
        intro t
        show y t ∈ ⨅ a : 𝓞 E, LinearMap.ker (ρK a - σ (a : E) • 1)
        refine (Submodule.mem_iInf _).2 fun a => ?_
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          sub_eq_zero]
        funext k
        rw [Pi.smul_apply, smul_eq_mul]
        exact sub_eq_zero.1 (key a k t)
      have hyC : ∀ t, (fun k => j (y t k)) ∈ Submodule.span C (Set.range fun i k => j (b i k)) := by
        intro t
        obtain ⟨coef, hcoef⟩ :=
          (Submodule.mem_span_range_iff_exists_fun K).1 (mem_span_of_mem _ b hsp' (hyE t))
        refine (Submodule.mem_span_range_iff_exists_fun C).2 ⟨fun i => j (coef i), ?_⟩
        funext k
        rw [← hcoef]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      rw [hxsum]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (c t) (hyC t)
  have hbA : ∀ i' k, j (b i' k) ∈ (algebraMap A C).range := by
    intro i' k
    have h : ∀ k, b i' k ∈ (algebraMap V K).range := (Submodule.mem_inf.1 (hbmem i')).1
    exact hA _ (h k)
  have hmA : ∀ i k, j (algebraMap V K (m i k)) ∈ (algebraMap A C).range := fun i k =>
    hA _ (RingHom.mem_range.2 ⟨m i k, rfl⟩)
  refine ⟨hli, hspanC, ?_⟩
  show Submodule.span A _ = stdLat A C g ⊓ (HT.eigSp ρC (j.comp σ)).restrictScalars A
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i', rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · show ∀ k, j (b i' k) ∈ (algebraMap A C).range
      exact hbA i'
    · show (fun k => j (b i' k)) ∈ HT.eigSp ρC (j.comp σ)
      rw [← hspanC]
      exact Submodule.subset_span ⟨i', rfl⟩
  · intro x hx
    have hx1 : ∀ k, x k ∈ (algebraMap A C).range := (Submodule.mem_inf.1 hx).1
    have hx2 : x ∈ HT.eigSp ρC (j.comp σ) := (Submodule.mem_inf.1 hx).2
    rw [← hspanC] at hx2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hx2
    have hc' : ∑ i', c i' • (fun k => j (b i' k)) = x := hc
    have hcA : ∀ i, c i ∈ (algebraMap A C).range := by
      intro i
      rw [← hcoef c i, hc']
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hmA i k) (hx1 k)
    choose α hα using fun i => RingHom.mem_range.1 (hcA i)
    rw [← hc']
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← hα i, algebraMap_smul]
    exact Submodule.smul_mem _ (α i) (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
