-- Prove2me | solution 1 for Formalism.L2.Col.trace_star_mul_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:58.970422+00:00
-- url     : https://prove2.me/submissions/9e77a6c7-366a-4312-8c71-375c4605b10e

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (a : E) (ha : a ≠ 0) : 0 < Algebra.trace ℚ E (star a * a) := by
  have key : ((Algebra.trace ℚ E (star a * a) : ℚ) : ℂ) =
      ((∑ σ : E →ₐ[ℚ] ℂ, Complex.normSq (σ a) : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings (E := ℂ)]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, map_mul]
    congr 1
    exact hconj σ.toRingHom a
  have key' : ((Algebra.trace ℚ E (star a * a) : ℚ) : ℝ)
      = ∑ σ : E →ₐ[ℚ] ℂ, Complex.normSq (σ a) := by
    apply Complex.ofReal_injective
    rw [← key]
    push_cast
    rfl
  have hpos : 0 < ∑ σ : E →ₐ[ℚ] ℂ, Complex.normSq (σ a) := by
    let σ0 : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
    refine Finset.sum_pos' (fun σ _ => Complex.normSq_nonneg _) ⟨σ0, Finset.mem_univ _, ?_⟩
    exact Complex.normSq_pos.mpr ((map_ne_zero σ0).mpr ha)
  exact_mod_cast key' ▸ hpos
end Formalism.L2.Col
