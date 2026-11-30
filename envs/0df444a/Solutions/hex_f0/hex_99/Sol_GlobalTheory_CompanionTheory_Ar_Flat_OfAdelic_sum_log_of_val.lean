-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.sum_log_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:49:06.998311+00:00
-- url     : https://prove2.me/submissions/948518b0-5dff-411b-bb23-08b0d16ebb9f

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
import Theorems.hex_f3.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_sum_log_embeddings_eq
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
open UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
theorem _root_.solution (r : HeightOneSpectrum (𝓞 F) →₀ ℚ) (M : ℕ) (α : F) (hα : α ≠ 0)
    (hval : ∀ v : HeightOneSpectrum (𝓞 F), ∃ n : ℤ, (n : ℚ) = M * r v ∧ v.valuation F α = WithZero.exp (-n))
    (hM : 0 < M) :
    ∑ σ : F →+* ℂ, Real.log ‖σ α‖ =
      M * r.sum fun v q => (q : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  choose n hn1 hn2 using hval
  have hsupp : ∀ v, n v ≠ 0 → v ∈ r.support := fun v hv => by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hv
    have := hn1 v
    rw [h0, mul_zero] at this
    exact_mod_cast this
  let n' : HeightOneSpectrum (𝓞 F) →₀ ℤ := Finsupp.onFinset r.support n hsupp
  have hn' : ∀ v, n' v = n v := fun v => rfl
  rw [sum_log_embeddings_eq F n' α hα (fun v => by rw [hn']; exact hn2 v),
    Finsupp.sum_of_support_subset n' (s := r.support) (fun v hv => hsupp v (by simpa [hn'] using hv)) _ (by simp),
    Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : (n v : ℝ) = M * (r v : ℝ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (hn1 v)
  rw [hn', h]
  ring
end GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
