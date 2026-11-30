-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.SplitEmbedding.covol_oneT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:44.654743+00:00
-- url     : https://prove2.me/submissions/eb176da6-dab9-42a0-8304-1d8d30300696

import Mathlib
import Definitions.hex_89.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BoxFundT
import Definitions.hex_21.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SwapMp
import Definitions.hex_dc.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MeasurablePhiInv
import Definitions.hex_98.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbSInjective
import Theorems.hex_d8.hex_9d.Thm_Formalism_L2_SG_NGCut_SplitEmbedding_pi_const_smul
import Theorems.hex_a8.hex_a4.Thm_Formalism_L2_SG_NGCut_SplitEmbedding_exists_fd
import Theorems.hex_a9.hex_52.Thm_Formalism_L2_SG_NGCut_SplitEmbedding_idealCovolC
import Theorems.hex_84.hex_06.Thm_Formalism_L2_SG_NGCut_SplitEmbedding_triFundT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open MeasureTheory NumberField NumberField.mixedEmbedding
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.SplitEmbedding
namespace Formalism.L2.SG.NGCut.SplitEmbedding
theorem _root_.solution (K : Type) [Field K] [NumberField K] [IsEmpty {w : InfinitePlace K // w.IsReal}]
    (ι : Type) [Fintype ι] (φ : ι → (K →+* ℂ)) (σ : ι ≃ {w : InfinitePlace K // w.IsComplex})
    (hφ : ∀ i, φ i = (σ i).1.embedding ∨ φ i = ComplexEmbedding.conjugate (σ i).1.embedding)
    (P : Type) [Fintype P] [DecidableEq P] (h : P → ℕ)
    (B : ∀ _ : P, (P → ι → ℂ) → (P → ι → ℂ) → (ι → ℂ))
    (hBm : ∀ p, Measurable (fun z : (P → ι → ℂ) × (P → ι → ℂ) => B p z.1 z.2))
    (hBd : ∀ p (x x' y y' : P → ι → ℂ), (∀ q, h q < h p → x q = x' q ∧ y q = y' q) → B p x y = B p x' y')
    (hB0 : ∀ p (x : P → ι → ℂ), B p x 0 = 0)
    (c : ℝ) (hc : 0 ≤ c) (I : P → (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) (Λ : P → AddSubgroup K)
    (hΛ : ∀ p, ∀ a ∈ Λ p, a ∈ (I p : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) (k : P → ℕ)
    (hk : ∀ p, (Λ p).relIndex
      (((I p : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K).toAddSubgroup) = k p)
    (hk0 : ∀ p, k p ≠ 0) (s : P → ℂ) (hs : ∀ p, s p ≠ 0)
    (τ : ∀ _ : P, (P → ι → ℂ) → (ι → ℂ))
    (hτ : ∀ p (x x' : P → ι → ℂ), (∀ q, h q < h p → x q = x' q) → τ p x = τ p x')
    (hinv : ∀ γ : P → ι → ℂ, (∀ p, γ p - τ p γ ∈ (Λ p).map (embS φ (s p))) → ∃ γ' : P → ι → ℂ,
      (∀ p, γ' p - τ p γ' ∈ (Λ p).map (embS φ (s p))) ∧ ∀ g, mlaw B γ' (mlaw B γ g) = g ∧ mlaw B γ (mlaw B γ' g) = g)
    (Kset : Set (P → ι → ℂ)) (hK : MeasurableSet Kset)
    (hKd : ∀ g, ∃! γ : P → ι → ℂ, (∀ p, γ p - τ p γ ∈ (Λ p).map (embS φ (s p))) ∧ mlaw B γ g ∈ Kset) :
    (Measure.pi fun _ : P => Measure.pi fun _ : ι => ENNReal.ofReal c • (volume : Measure ℂ)) Kset =
      ∏ p, ENNReal.ofReal (c ^ Fintype.card ι * k p *
        (FractionalIdeal.absNorm (I p : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        2⁻¹ ^ Fintype.card ι * √|(discr K : ℝ)| * ‖s p‖ ^ (2 * Fintype.card ι)) := by
  have hsf : SigmaFinite (ENNReal.ofReal c ^ Fintype.card ι • (volume : Measure (ι → ℂ))) := by
    rw [show ENNReal.ofReal c ^ Fintype.card ι = ((c.toNNReal ^ Fintype.card ι : NNReal) : ENNReal) by
      rw [ENNReal.coe_pow]; rfl]
    exact (inferInstance : SigmaFinite ((c.toNNReal ^ Fintype.card ι) • (volume : Measure (ι → ℂ))))
  have hFex : ∀ p, ∃ F : Set (ι → ℂ), MeasurableSet F ∧
      ∀ v, ∃! a : Λ p, (fun i => s p * φ i a) + v ∈ F := fun p =>
    exists_fd K ι φ σ hφ (I p) (Λ p) (hΛ p) (by rw [hk p]; exact hk0 p) (s p) (hs p)
  choose F hFm hFd using hFex
  have hFd' : ∀ p (v : ι → ℂ), ∃! a : (Λ p).map (embS φ (s p)), (a : ι → ℂ) + v ∈ F p := by
    intro p v
    obtain ⟨a, ha, hu⟩ := hFd p v
    refine ⟨⟨embS φ (s p) a, AddSubgroup.mem_map_of_mem _ a.2⟩, ha, ?_⟩
    rintro ⟨b, hb⟩ hbF
    obtain ⟨a', ha', rfl⟩ := AddSubgroup.mem_map.mp hb
    have hae := hu ⟨a', ha'⟩ hbF
    subst hae
    rfl
  have hcK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hcA : ∀ p, Countable ((Λ p).map (embS φ (s p))) := fun p =>
    Function.Surjective.countable
      (f := fun a : Λ p => (⟨embS φ (s p) a, AddSubgroup.mem_map_of_mem _ a.2⟩ :
        (Λ p).map (embS φ (s p))))
      (by
        rintro ⟨b, hb⟩
        obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hb
        exact ⟨⟨a, ha⟩, rfl⟩)
  rw [pi_const_smul c]
  rw [triFundT P (fun _ => ι → ℂ) (fun _ => ENNReal.ofReal c ^ Fintype.card ι • volume) h B hBm hBd
    hB0 τ hτ (fun p => (Λ p).map (embS φ (s p))) hinv F hFm hFd' Kset hK hKd]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, idealCovolC K ι φ σ hφ (I p) (Λ p) (hΛ p) (k p) (hk p)
    (hk0 p) (s p) (hs p) (F p) (hFm p) (hFd p), ← ENNReal.ofReal_pow hc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end Formalism.L2.SG.NGCut.SplitEmbedding
