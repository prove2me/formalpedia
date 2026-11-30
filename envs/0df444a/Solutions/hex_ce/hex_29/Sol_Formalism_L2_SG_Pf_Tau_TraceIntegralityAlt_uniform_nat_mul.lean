-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:33.648298+00:00
-- url     : https://prove2.me/submissions/f3c48ca5-2d5c-4382-aeae-1fac94f079e2

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
namespace Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution {A : Type} [CommRing A] (R : Subring A) {ι : Type} [Fintype ι] (f : ι → A)
    (h : ∀ i, ∃ m : ℕ, 1 ≤ m ∧ (m : A) * f i ∈ R) : ∃ m : ℕ, 1 ≤ m ∧ ∀ i, (m : A) * f i ∈ R := by
  classical
  choose m hm hmf using h
  refine ⟨∏ i, m i, Finset.one_le_prod' fun i _ => hm i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [show (m i : A) * (∏ j ∈ Finset.univ.erase i, (m j : A)) * f i =
    (∏ j ∈ Finset.univ.erase i, (m j : A)) * ((m i : A) * f i) by ring]
  exact mul_mem (prod_mem fun j _ => natCast_mem _ _) (hmf i)
end Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
