-- Prove2me | solution 1 for GlobalTheory.UnramDiscr.ine_le_fixingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:15.606833+00:00
-- url     : https://prove2.me/submissions/9a702eb4-ced6-4103-8620-db50322bcaab

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
import Theorems.hex_01.hex_e4.Thm_GlobalTheory_UnramDiscr_mem_of_isIntegral
import Theorems.hex_c1.hex_a0.Thm_GlobalTheory_UnramDiscr_embedding_eq
import Theorems.hex_ef.hex_e7.Thm_GlobalTheory_UnramDiscr_not_valuation_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr
namespace GlobalTheory.UnramDiscr
theorem _root_.solution :
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (q : ℕ), q.Prime →
      ¬ ((q : ℤ) ∣ discr K) → ∀ A : ValuationSubring (AlgebraicClosure ℚ),
      Formalism.MainNotions.V.Lang.IsPlaceAbove ℚ A q →
      Formalism.MainNotions.V.Lang.Ine (F := ℚ) A ≤ K.fixingSubgroup := by
  intro K _ q hq hd A ⟨v, hv, hqv⟩ σ hσ
  have hA : A.valuation (q : AlgebraicClosure ℚ) < 1 := by
    simpa using (hv _).mpr hqv
  have key := embedding_eq A (not_valuation_lt_one A hq hA hd)
    ((σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp K.subtype) K.subtype (fun x => by
      refine hσ.2 _ ((A.valuation_le_one_iff _).mpr (mem_of_isIntegral A ?_))
      exact (RingOfIntegers.isIntegral_coe x).map (K.subtype.toIntAlgHom))
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact DFunLike.congr_fun key ⟨x, hx⟩
end GlobalTheory.UnramDiscr
