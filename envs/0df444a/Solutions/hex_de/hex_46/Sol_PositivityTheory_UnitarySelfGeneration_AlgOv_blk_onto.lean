-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.blk_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:17.134994+00:00
-- url     : https://prove2.me/submissions/2d91c3b5-0964-44f4-a42a-5c3f294add24

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_b0.hex_bc.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_map_ev
import Theorems.hex_fc.hex_ab.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_extend_hom
import Theorems.hex_5d.hex_f8.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_evC_eq
import Theorems.hex_99.hex_fb.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_ev_div_of_mem
import Theorems.hex_3c.hex_23.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_coord_ne
import Theorems.hex_97.hex_d7.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_chart_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {z : (Σ _ : Unit, I) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (ι := fun _ : Unit => I) (y ∘ blk k₀ ix))) :
    ∃ w ∈ mcPts (mCoordIdeal y), ∃ a : ℂ, a ≠ 0 ∧ ∀ p, z p = a * w (blk k₀ ix p) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hz.1 ()
  have hy₀ : y ⟨k₀, ix i₀⟩ ≠ 0 := coord_ne hz hi₀
  let φ : MRing (fun _ : Unit => I) →+* ℂ := (aeval fun p : Σ _ : Unit, I => z p / z ⟨(), i₀⟩).toRingHom
  let a : MRing (fun _ : Unit => I) →+* Ω :=
    (aeval fun p : Σ _ : Unit, I => y (blk k₀ ix p) / y ⟨k₀, ix i₀⟩).toRingHom
  have hker : ∀ g, a g = 0 → φ g = 0 := chart_rel hz (fun _ => i₀) fun _ => hi₀
  have := RingHom.ker_isPrime φ
  have hu : ∀ s : (RingHom.ker φ).primeCompl, IsUnit (a s) := fun s => IsUnit.mk0 _ fun h => s.2 (hker _ h)
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime (RingHom.ker φ)) hu)
  have haV : ∀ g, a g ∈ V := fun g => by
    simpa using hV (algebraMap _ _ g)
  have hmax : ∀ g, (⟨a g, haV g⟩ : V) ∈ IsLocalRing.maximalIdeal V ↔ φ g = 0 := fun g => by
    have e : (⟨a g, haV g⟩ : V) = (IsLocalization.lift (S := Localization.AtPrime (RingHom.ker φ)) hu).codRestrict
        V.toSubring hV (algebraMap _ _ g) := Subtype.ext (by simp)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, e]
    erw [isUnit_map_iff]
    rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker φ)]
    exact not_not
  have hc : ∀ k, ∃ c : ι k, (y ⟨k, c⟩ ≠ 0 ∧ ∀ i, y ⟨k, i⟩ / y ⟨k, c⟩ ∈ V) ∧
      (k = k₀ → y ⟨k, c⟩ = y ⟨k₀, ix i₀⟩) := fun k => by
    by_cases hk : k = k₀
    · subst hk
      refine ⟨ix i₀, ⟨hy₀, fun i => ?_⟩, fun _ => rfl⟩
      simpa [a, blk] using haV (X ⟨(), ix.symm i⟩)
    · obtain ⟨i₁, hi₁⟩ := hy k
      obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (y ⟨k, i⟩))
        ⟨i₁, Finset.mem_univ _⟩
      have h0 : y ⟨k, c⟩ ≠ 0 := fun h => hi₁ (by simpa [h] using hc i₁ (Finset.mem_univ _))
      refine ⟨c, ⟨h0, fun i => ?_⟩, fun h => (hk h).elim⟩
      rw [← V.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hc i (Finset.mem_univ _)) zero_le
  choose c hc hc₀ using hc
  let ψ : MRing ι →+* V := (aeval fun p : Σ k, ι k => (⟨y p / y ⟨p.1, c p.1⟩, (hc p.1).2 p.2⟩ : V)).toRingHom
  have hψ : ∀ f, (ψ f : Ω) = aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) f := fun f =>
    map_ev V.subtype _ f
  have hψr : ∀ g, ψ (rename (blk k₀ ix) g) = ⟨a g, haV g⟩ := fun g => Subtype.ext (by
    rw [hψ, aeval_rename]
    congr 2
    funext p
    exact congrArg (y (blk k₀ ix p) / ·) (hc₀ k₀ rfl))
  obtain ⟨χ, h1, h2⟩ := extend_hom (rename (blk k₀ ix) : MRing (fun _ : Unit => I) →ₐ[ℤ] MRing ι).toRingHom
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ _) (by
      rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ (MRing ι))]
      exact RingHom.finiteType_algebraMap.2 inferInstance))
    ((IsLocalRing.maximalIdeal V).comap ψ) φ (Ideal.ext fun g => by
      refine Iff.trans (hmax g).symm ?_
      rw [← hψr]
      rfl)
  refine ⟨fun p => χ (X p), ⟨fun k => ⟨c k, ?_⟩, fun f hf => ?_⟩, z ⟨(), i₀⟩, hi₀, fun p => ?_⟩
  · have := h2 (X ⟨k, c k⟩ - 1) (by
      rw [Ideal.mem_comap, show ψ (X ⟨k, c k⟩ - 1) = 0 from Subtype.ext (by
        rw [hψ]; simp [(hc k).1])]
      exact zero_mem _)
    rw [map_sub, map_one, sub_eq_zero] at this
    simp [this]
  · rw [evC_eq]
    refine ((map_ev χ X f).symm.trans (congrArg χ (aeval_X_left_apply f))).trans (h2 f ?_)
    rw [Ideal.mem_comap, show ψ f = 0 from Subtype.ext (by
      rw [hψ]; exact ev_div_of_mem hf fun k => y ⟨k, c k⟩)]
    exact zero_mem _
  · have := h1 (X p)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, φ, aeval_X] at this
    exact (mul_div_cancel₀ _ hi₀).symm.trans (congrArg _ this.symm)
end PositivityTheory.UnitarySelfGeneration.AlgOv
