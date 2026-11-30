-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.interior_projB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:15.791301+00:00
-- url     : https://prove2.me/submissions/6110d34a-332a-4462-ad9c-259e446034bc

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_73.hex_0e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LogResStC
import Definitions.hex_af.hex_23.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_49.hex_60.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypStalk
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypB
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_d3.hex_86.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHyp
import Theorems.hex_65.hex_37.Thm_ReciprocityTheory_AnForm_R_mem_projB_iff
import Theorems.hex_cc.hex_e1.Thm_ReciprocityTheory_AnForm_R_chartOpen_cover
import Theorems.hex_4f.hex_87.Thm_ReciprocityTheory_AnForm_R_evaluation_eq_zero_iff_mem_primeIdealOf
import Theorems.hex_1b.hex_3e.Thm_ReciprocityTheory_AnForm_R_exists_relevant_minimalPrime_of_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P)
    (hD : IsMultiHomogIdeal D) (hmin : ∀ q ∈ P.minimalPrimes, IsRelevant q → ¬ D ≤ q) :
    interior (projB P D hP : Set (projX P hP)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨p, hp⟩ := chartOpen_cover hP x
  have hA : IsAffineOpen (chartOpen hP p).1 := (chartOpen hP p).2
  obtain ⟨𝔮, h𝔮min, h𝔮le⟩ :=
    Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ (hA.primeIdealOf ⟨x, hp⟩).asIdeal)
  have h𝔮p : 𝔮.IsPrime := h𝔮min.1.1
  let η : PrimeSpectrum Γ(projX P hP, (chartOpen hP p).1) := ⟨𝔮, h𝔮p⟩
  have hspec : hA.fromSpec η ⤳ x := by
    have h1 : η ⤳ hA.primeIdealOf ⟨x, hp⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp h𝔮le
    have h2 := h1.map (hA.fromSpec).continuous
    rwa [hA.fromSpec_primeIdealOf] at h2
  have hηO : hA.fromSpec η ∈ interior (projB P D hP : Set (projX P hP)) :=
    hspec.mem_open isOpen_interior hx
  have hηU : hA.fromSpec η ∈ (chartOpen hP p).1 := hA.range_fromSpec.le ⟨η, rfl⟩
  have hηB : hA.fromSpec η ∈ (projB P D hP : Set (projX P hP)) := interior_subset hηO
  rw [SetLike.mem_coe, mem_projB_iff hP hD p _ hηU] at hηB
  have hpη : hA.primeIdealOf ⟨hA.fromSpec η, hηU⟩ = η :=
    (hA.fromSpec).isOpenEmbedding.injective (hA.fromSpec_primeIdealOf ⟨hA.fromSpec η, hηU⟩)
  let θ : MvPolynomial (Σ k, ι k) ℂ →+* Γ(projX P hP, (chartOpen hP p).1) :=
    (gammaChart hP p).symm.toRingHom.comp (Ideal.Quotient.mk (chartIdeal P p))
  have hθs : Function.Surjective θ :=
    (gammaChart hP p).symm.surjective.comp Ideal.Quotient.mk_surjective
  have hθk : RingHom.ker θ = chartIdeal P p := by
    ext f
    simp [θ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hDM : D ≤ 𝔮.comap θ := fun f hf => by
    have h1 := hηB f hf
    rw [evaluation_eq_zero_iff_mem_primeIdealOf hA _ hηU, hpη] at h1
    exact h1
  have hMmin : 𝔮.comap θ ∈ (chartIdeal P p).minimalPrimes := by
    refine ⟨⟨Ideal.comap_isPrime θ 𝔮, fun f hf => ?_⟩, fun J hJ hJM => ?_⟩
    · have : θ f = 0 := by rw [← RingHom.mem_ker, hθk]; exact hf
      show θ f ∈ 𝔮
      rw [this]; exact 𝔮.zero_mem
    · haveI := hJ.1
      have hk : RingHom.ker θ ≤ J := hθk ▸ hJ.2
      have hJ' : (J.map θ).IsPrime := Ideal.map_isPrime_of_surjective hθs hk
      have hle : J.map θ ≤ 𝔮 := Ideal.map_le_iff_le_comap.mpr hJM
      have h3 : 𝔮 ≤ J.map θ := h𝔮min.2 ⟨hJ', bot_le⟩ hle
      calc 𝔮.comap θ ≤ (J.map θ).comap θ := Ideal.comap_mono h3
        _ = J := by rw [Ideal.comap_map_of_surjective θ hθs, sup_eq_left]; exact le_trans (by
            rw [← RingHom.ker_eq_comap_bot]) hk
  obtain ⟨q, hq, hrel, hDq⟩ := exists_relevant_minimalPrime_of_chart hP hD p _ hMmin hDM
  exact hmin q hq hrel hDq
end ReciprocityTheory.AnForm.R
