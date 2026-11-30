-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ind_hom_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:51:51.888253+00:00
-- url     : https://prove2.me/submissions/71f6f202-c724-4a17-b72f-42db3ef9696f

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Theorems.hex_b0.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_aeval_monomial_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open MvPolynomial
variable {k K L : Type*} [CommRing k] [Field K] [CommRing L] [Algebra k L] [Algebra K L]
  {n δ : ℕ} (y : Fin n → L) (θ : Fin δ → L) (J : ℕ → Submodule K L) (Δ : Fin n → Derivation k L L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hY : ∀ (m : Fin n →₀ ℕ) i, aeval y (monomial m (1 : K)) * θ i ∈ J m.degree) {a : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous a) (i : Fin δ) : aeval y p * θ i ∈ J a := by
  rw [← support_sum_monomial_coeff p, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hd : m.degree = a := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero h)
  rw [aeval_monomial_eq_smul, smul_mul_assoc, ← hd]
  exact Submodule.smul_mem _ _ (hY m i)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
