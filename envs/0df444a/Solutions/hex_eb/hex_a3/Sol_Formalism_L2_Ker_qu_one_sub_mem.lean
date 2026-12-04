-- Prove2me | solution 1 for Formalism.L2.Ker.qu_one_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:28.959983+00:00
-- url     : https://prove2.me/submissions/2de7ad10-8f0f-4725-aec3-e902a8cae9f7

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_e9.hex_ca.Thm_Formalism_L2_Ker_qu_tow
import Theorems.hex_03.hex_98.Thm_Formalism_L2_Ker_qu_move
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fb.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_approx
import Theorems.hex_ce.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_val_R


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 E)) (k : ℕ) (hI : ∀ a ∈ v.asIdeal ^ k, algebraMap (𝓞 F) (𝓞 E) a ∈ I) :
    1 - quE E v ∈ I.map (toRInt F E) := by
  have he : Formalism.L2.G.sgl F v 1 ∈ intAd F := qu_sgl_int v 1 (one_mem _)
  have hc : AdeleIntA.IsInt (1 - Formalism.L2.G.sgl F v 1) := fun v' => (intAd F).sub_mem (intAd F).one_mem he v'
  have hn0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ≠ 0 := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  have hr0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ^ k ≠ 0 := pow_ne_zero _ hn0
  have hrk : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ^ k ∈ v.asIdeal ^ k := Ideal.pow_mem_pow (Ideal.absNorm_mem _) k
  generalize ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ^ k = r at hr0 hrk
  obtain ⟨a, ha⟩ := AdeleIntA.exists_approx (1 - Formalism.L2.G.sgl F v 1) hc r hr0
  have hak : a ∈ v.asIdeal ^ k := by
    have h1 := ha v
    have h2 : (1 - Formalism.L2.G.sgl F v 1 : FiniteAdeleRing (𝓞 F) F) v = 0 := by
      show evalV F v (1 - Formalism.L2.G.sgl F v 1) = 0
      rw [map_sub, map_one, Formalism.L2.G.sgl_apply_same, sub_self]
    rw [h2, zero_sub, Valuation.map_neg, AdeleIntA.val_R] at h1
    rw [← intValuation_le_pow_iff_mem] at hrk ⊢
    exact h1.trans hrk
  have hrF : algebraMap (𝓞 F) F r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hr0
  have hd : algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F r)⁻¹ *
      ((1 - Formalism.L2.G.sgl F v 1) - algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F a)) ∈ intAd F := by
    intro v'
    show algebraMap F (v'.adicCompletion F) (algebraMap (𝓞 F) F r)⁻¹ *
      ((1 - Formalism.L2.G.sgl F v 1 : FiniteAdeleRing (𝓞 F) F) v' - algebraMap F (v'.adicCompletion F) (algebraMap (𝓞 F) F a)) ∈ _
    rw [mem_adicCompletionIntegers, map_mul, map_inv₀, map_inv₀, AdeleIntA.val_R]
    exact inv_mul_le_one_of_le₀ (ha v') zero_le
  have hdec : (1 : FiniteAdeleRing (𝓞 F) F) - Formalism.L2.G.sgl F v 1 = algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F a) +
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F r) * (algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F r)⁻¹ *
      ((1 - Formalism.L2.G.sgl F v 1) - algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F a))) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hrF, (algebraMap F (FiniteAdeleRing (𝓞 F) F)).map_one, one_mul]; ring
  have e2 : 1 - quE E v = toRInt F E (algebraMap (𝓞 F) (𝓞 E) a) + toRInt F E (algebraMap (𝓞 F) (𝓞 E) r) * ⟨(1 : E) ⊗ₜ[F] _, qu_right _ hd⟩ := by
    apply Subtype.ext
    show (1 : AfE F E) - (1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v 1 =
      (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) a)) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F) +
        ((algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * ((1 : E) ⊗ₜ[F] _)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, qu_tow, qu_tow, qu_move, qu_move, mul_one, ← TensorProduct.tmul_add, ← hdec,
      TensorProduct.tmul_sub]
    rfl
  rw [e2]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ (hI a hak)) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hI r hrk)))
end Formalism.L2.Ker
