-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.matSmooth_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:06:22.239992+00:00
-- url     : https://prove2.me/submissions/59fafd80-9eb6-4c2e-b44b-295544fcfd39

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_73.hex_63.Thm_GlobalTheory_ApproxOnto_eventually_onto
import Theorems.hex_bf.hex_62.Thm_GlobalTheory_EisCont_Dominated_refl
import Theorems.hex_19.hex_1c.Thm_GlobalTheory_EisCont_Smooth_MatSmooth_continuous
import Theorems.hex_82.hex_2b.Thm_GlobalTheory_EisCont_Smooth_avg_mul
import Theorems.hex_65.hex_3f.Thm_GlobalTheory_EisCont_Smooth_exists_bump
import Theorems.hex_83.hex_fd.Thm_GlobalTheory_EisCont_Smooth_integrable_avg
import Theorems.hex_70.hex_be.Thm_GlobalTheory_EisCont_Smooth_matSmooth_avg
import Theorems.hex_9d.hex_64.Thm_GlobalTheory_EisCont_Smooth_tendsto_avg
import Theorems.hex_bc.hex_eb.Thm_GlobalTheory_EisCont_finiteDimensional_span_domSet
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
variable [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
include μ
theorem solution [LocallyCompactSpace G] {P K : Subgroup G} {δ : P →* ℝ≥0} {χ : P →* Circle} {t : ℂ}
    (hI : ∀ g : G, ∃ p : P, ∃ k ∈ K, g = p * k)
    (hK : ∀ k ∈ K, ∃ κ, ι κ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ ∀ y, k * j y = j (κ * y * κ⁻¹) * k)
    (hφ : φ ∈ indSpace δ K χ t) : MatSmooth j ι φ := by
  let W : Submodule ℂ (G → ℂ) :=
    { carrier := {ψ | ψ ∈ domSet δ K χ t φ ∧ Continuous ψ}
      zero_mem' := ⟨⟨fun _ _ => by simp, fun _ _ _ => by simp⟩, continuous_zero⟩
      add_mem' := fun h h' => ⟨⟨fun p g => by simp only [Pi.add_apply, h.1.1 p g, h'.1.1 p g, mul_add], fun c hc g => by
        simpa only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_zero] using
          congrArg₂ (· + ·) (h.1.2 c hc g) (h'.1.2 c hc g)⟩, h.2.add h'.2⟩
      smul_mem' := fun a ψ h => ⟨⟨fun p g => by simp only [Pi.smul_apply, h.1.1 p g, smul_eq_mul]; ring, fun c hc g => by
        simpa only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm a, mul_zero] using
          congrArg (a * ·) (h.1.2 c hc g)⟩, h.2.const_smul a⟩ }
  haveI := GlobalTheory.EisCont.finiteDimensional_span_domSet G P K δ χ t φ hI hφ.2.2
  haveI : FiniteDimensional ℂ W :=
    Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (domSet δ K χ t φ)) fun ψ h => Submodule.subset_span h.1
  choose f hf hs hm using fun i : ℕ => exists_bump hι h1 μ (Metric.ball_mem_nhds 1 (Nat.one_div_pos_of_nat (n := i)))
  have hW : ∀ i, ∀ ψ ∈ W, avg j ι μ (f i) ψ ∈ W := fun i ψ h => by
    refine ⟨⟨fun p g => ?_, fun c hc g => ?_⟩, (matSmooth_avg hι h1 μ hj (hf i) h.2).continuous⟩
    · simp only [avg, mul_assoc (p : G), h.1.1 p, ← integral_const_mul, mul_smul_comm]
    · choose κ h2 h3 using hK
      simp only [Finsupp.sum, fun k : K => avg_mul hι h1 μ (ψ := ψ) (hf i) (h2 _ k.2) (h3 _ k.2) g]
      simp only [avg, ← integral_const_mul]
      rw [← integral_finsetSum _ fun (k : K) _ =>
        (integrable_avg hι h1 μ hj (hf i) (ψ := fun x => ψ (x * k)) (h.2.comp (by fun_prop)) g).const_mul _]
      refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
      simpa only [Finsupp.sum, Finset.smul_sum, mul_smul_comm, smul_zero] using
        congrArg (f i (ι y⁻¹ * 1) • ·) (h.1.2 c hc (g * j y))
  let T : ℕ → W →ₗ[ℂ] W := fun i =>
    { toFun := fun ψ => ⟨_, hW i ψ.1 ψ.2⟩
      map_add' := fun a b => Subtype.ext (funext fun g => by
        simpa only [avg, Submodule.coe_add, Pi.add_apply, smul_add] using
          integral_add (integrable_avg hι h1 μ hj (hf i) a.2.2 g) (integrable_avg hι h1 μ hj (hf i) b.2.2 g))
      map_smul' := fun c a => Subtype.ext (funext fun g => by
        simp only [avg, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, ← integral_smul, smul_comm c]) }
  obtain ⟨i, hi⟩ := GlobalTheory.ApproxOnto.eventually_onto G W T fun ψ g => tendsto_avg hι h1 μ hj hf hs hm ψ.2.2 g
  obtain ⟨ψ, e⟩ := hi ⟨φ, ⟨hφ.1, .refl K φ⟩, hφ.2.1⟩
  exact (show avg j ι μ (f i) ψ = φ from congrArg Subtype.val e) ▸ matSmooth_avg hι h1 μ hj (hf i) ψ.2.2
