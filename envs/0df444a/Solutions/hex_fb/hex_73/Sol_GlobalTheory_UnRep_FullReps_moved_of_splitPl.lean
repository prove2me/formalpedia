-- Prove2me | solution 1 for GlobalTheory.UnRep.FullReps.moved_of_splitPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:59:24.315689+00:00
-- url     : https://prove2.me/submissions/8c02fd4d-66e7-4a5a-af20-9ed371ebf547

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryClassNumberDecomposition
import Definitions.hex_ba.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupportStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_UnRep_StdInhab_bar_bar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.FullReps
open GlobalTheory.AdLat.Translate GlobalTheory.UnRep.SmallMat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnRep.FullReps
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : SplitPl (IsCMField.complexConj E) v) (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)) = v.asIdeal) :
    Moved (IsCMField.complexConj E) P := by
  obtain ⟨Q, hQ, hQv, hm⟩ := hv
  by_contra hn
  have key : ∀ a ∈ P, H.bar a ∈ P := by
    intro a ha
    by_contra hb
    exact hn ⟨a, ha, H.bar a, H.bar_eq a, hb⟩
  have hle : Q ≤ P := by
    intro a ha
    have hfix : IsCMField.complexConj E ((a * H.bar a : 𝓞 E) : E) = ((a * H.bar a : 𝓞 E) : E) := by
      rw [← H.bar_eq, map_mul, StdInhab.bar_bar, mul_comm]
    have hmem := (IsCMField.complexConj_eq_self_iff E _).1 hfix
    have hint : IsIntegral ℤ (⟨_, hmem⟩ : maximalRealSubfield E) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (maximalRealSubfield E) E)
        (algebraMap (maximalRealSubfield E) E).injective).1 (a * H.bar a).2
    obtain ⟨x, e⟩ : ∃ x : 𝓞 (maximalRealSubfield E),
        algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) x = a * H.bar a := ⟨⟨_, hint⟩, rfl⟩
    have h1 : x ∈ v.asIdeal := by
      rw [← hQv, Ideal.mem_comap, e]
      exact Q.mul_mem_right _ ha
    rw [← hPv, Ideal.mem_comap, e] at h1
    rcases hP.mem_or_mem h1 with h | h
    · exact h
    · rw [← StdInhab.bar_bar H a]; exact key _ h
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv]
    exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective _ _)
  exact hn ((hQ.isMaximal hQ0).eq_of_le hP.ne_top hle ▸ hm)
end GlobalTheory.UnRep.FullReps
