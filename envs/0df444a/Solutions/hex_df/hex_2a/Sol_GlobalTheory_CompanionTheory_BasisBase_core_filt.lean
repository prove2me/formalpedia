-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasisBase.core_filt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:58.027329+00:00
-- url     : https://prove2.me/submissions/119b619f-ddbb-407c-b8cc-9b3cb3252ea7

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Theorems.hex_77.hex_e4.Thm_GlobalTheory_CompanionTheory_BasisBase_gr_decomp
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_CompanionTheory_BasisBase_tens_dual
import Theorems.hex_3a.hex_e2.Thm_GlobalTheory_CompanionTheory_BasisBase_core_expand
import Theorems.hex_25.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_BasisBase_dividedPowerFiltration_anti__e3772404298f
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'
namespace GlobalTheory.CompanionTheory.BasisBase
theorem _root_.solution {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} {γ : DividedPowers I} {m : ℕ}
    (S : GrSplit K γ m) {V : Type w'} [AddCommGroup V] [Module K V] {W : Type w'} {Y : Type w'} [AddCommGroup W] [Module B W]
    [AddCommGroup Y] {M : Fin m → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (e : ∀ i, V →ₗ[K] M i) (μ : V → W) (qo : W →+ Y) {f : ∀ i, S.N i → M i → Y}
    (hT : Tens K f) (hf : ∀ i n x, f i n (e i x) = qo (S.ν i n • μ x)) {a : ℕ} (bs : Fin a → V)
    (φ : V →ₗ[K] K) (k : ℕ) (hk : ∀ i : Fin m, k ≤ (i : ℕ) ∨ ∀ x, e i x = 0 → φ x = 0)
    (g : Fin a → B) (hg : qo (∑ t, g t • μ (bs t)) = 0) :
    ∑ t, g t * algebraMap K B (φ (bs t)) ∈ pdP γ k := by
  obtain ⟨G, hG⟩ := hT
  choose n hn using fun t => (gr_decomp γ m S).1 (g t)
  have h1 := core_expand S e μ qo G hG hf bs (fun i t => n t i)
  have hsum : (∑ t, (∑ i, S.ν i (n t i)) • μ (bs t)) = ∑ t, g t • μ (bs t) :=
    Finset.sum_congr rfl fun t _ => by rw [← hn t]
  rw [hsum, hg] at h1
  have h2 : (fun i => ∑ t, n t i ⊗ₜ[K] e i (bs t)) = 0 := G.injective (by rw [← h1, map_zero])
  have key : ∑ t, g t * algebraMap K B (φ (bs t)) =
      ∑ i, ∑ t, S.ν i (n t i) * algebraMap K B (φ (bs t)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hn t, Finset.sum_mul]
  rw [key]
  refine Ideal.sum_mem _ fun i _ => ?_
  rcases hk i with hki | hki
  · exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_right _ _ (dividedPowerFiltration_anti' γ hki (S.mem i _))
  · have h4 := tens_dual (e i) φ hki (fun t => n t i) bs (congrFun h2 i)
    have h3 := congrArg (S.ν i) h4
    rw [map_sum, map_zero] at h3
    have h5 : ∑ t, S.ν i (n t i) * algebraMap K B (φ (bs t)) = 0 := by
      rw [← h3]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, Algebra.smul_def, mul_comm]
    rw [h5]
    exact Ideal.zero_mem _
end GlobalTheory.CompanionTheory.BasisBase
