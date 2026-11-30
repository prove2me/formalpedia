-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.split_element_exists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:44:01.745244+00:00
-- url     : https://prove2.me/submissions/4f8fc760-3247-46b0-aad7-e0d2be49326e

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Theorems.hex_7e.hex_c7.Thm_Formalism_L2_PairingIndexBounds_Rec_genPow
import Theorems.hex_b2.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Rec_mem_cQ
import Theorems.hex_70.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Rec_cQ_cQ
import Theorems.hex_cc.hex_77.Thm_Formalism_L2_PairingIndexBounds_Rec_cQ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution : RecSplitElt := by
  intro D a ha0 hsplit
  classical
  have hfin : {Q : HeightOneSpectrum (𝓞 D.host.E) | Q.asIdeal ∣ Ideal.span {a}}.Finite :=
    Ideal.finite_factors (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha0)
  let S0 := hfin.toFinset
  let S := S0 ∪ S0.image (cQ D)
  let r := WellOrderingRel (α := HeightOneSpectrum (𝓞 D.host.E))
  let Sp := S.filter (fun Q => r Q (cQ D Q))
  choose g hg0 hgQ hgM using genPow D
  let π := ∏ Q ∈ Sp, g Q
  have hπ0 : π ≠ 0 := Finset.prod_ne_zero_iff.2 fun Q _ => hg0 Q
  have hmemπ : ∀ M : Ideal (𝓞 D.host.E), M.IsPrime → π ∈ M → ∃ Q ∈ Sp, Q.asIdeal = M := by
    intro M hM h
    obtain ⟨Q, hQ, hgm⟩ := (hM.prod_mem_iff).1 h
    exact ⟨Q, hQ, hgM Q M hM hgm⟩
  have hmemπb : ∀ M : Ideal (𝓞 D.host.E), M.IsPrime → cO D π ∈ M → ∃ Q ∈ Sp, (cQ D Q).asIdeal = M := by
    intro M hM h
    rw [map_prod] at h
    obtain ⟨Q, hQ, hgm⟩ := (hM.prod_mem_iff).1 h
    refine ⟨Q, hQ, ?_⟩
    have hM' : (M.comap (cO D)).IsPrime := Ideal.IsPrime.comap _
    have e := hgM Q _ hM' (Ideal.mem_comap.2 hgm)
    ext x
    rw [mem_cQ, e, Ideal.mem_comap, cO_cO]
  refine ⟨π, hπ0, ?_, ?_⟩
  · rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨Q₁, hQ₁, e₁⟩ := hmemπ M hM.isPrime (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    obtain ⟨Q₂, hQ₂, e₂⟩ := hmemπb M hM.isPrime (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have e : Q₁ = cQ D Q₂ := HeightOneSpectrum.ext (e₁.trans e₂.symm)
    have r1 : WellOrderingRel Q₁ (cQ D Q₁) := (Finset.mem_filter.1 hQ₁).2
    have r2 : WellOrderingRel Q₂ (cQ D Q₂) := (Finset.mem_filter.1 hQ₂).2
    rw [e, cQ_cQ] at r1
    exact asymm r2 r1
  · have hrad : π * cO D π ∈ (Ideal.span {a}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro J ⟨hJa, hJ⟩
      have haJ : a ∈ J := hJa (Ideal.mem_span_singleton_self a)
      have hJ0 : J ≠ ⊥ := by intro h; rw [h, Ideal.mem_bot] at haJ; exact ha0 haJ
      let Q : HeightOneSpectrum (𝓞 D.host.E) := ⟨J, hJ, hJ0⟩
      have hQS0 : Q ∈ S0 := by rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_iff_le.2 hJa
      rcases trichotomous_of WellOrderingRel Q (cQ D Q) with h | h | h
      · have hQ : Q ∈ Sp := Finset.mem_filter.2 ⟨Finset.mem_union_left _ hQS0, h⟩
        have : π ∈ J := Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem g hQ) (hgQ Q)
        exact Ideal.mul_mem_right _ J this
      · exact absurd h.symm (cQ_ne D Q (hsplit Q haJ))
      · have hQ : cQ D Q ∈ Sp := Finset.mem_filter.2
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQS0), by rw [cQ_cQ]; exact h⟩
        have h1 : cO D (g (cQ D Q)) ∈ J := (mem_cQ D Q _).1 (hgQ (cQ D Q))
        have : cO D π ∈ J := by
          rw [map_prod]
          exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun Q' => cO D (g Q')) hQ) h1
        exact Ideal.mul_mem_left J _ this
    obtain ⟨j, hj⟩ := hrad
    exact ⟨j, Ideal.mem_span_singleton.1 hj⟩
end Formalism.L2.PairingIndexBounds.Rec
