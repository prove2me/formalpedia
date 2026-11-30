-- Prove2me | solution 1 for GlobalTheory.FlagCurve.sum_powersetCard_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:11.11105+00:00
-- url     : https://prove2.me/submissions/dc8025f6-7dea-4eb6-b3a9-f240d3f3a1d6

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.FlagCurve
theorem _root_.solution {σ : Type} [DecidableEq σ] (S : Finset σ) (hS : S.Nonempty) (g : Finset σ → ℝ) :
    ∑ U ∈ S.powersetCard (S.card - 1), g U = ∑ q ∈ S, g (S.erase q) := by
  symm
  refine Finset.sum_bij (fun q _ => S.erase q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset _ _, Finset.card_erase_of_mem hq⟩
  · intro q1 h1 q2 h2 h
    exact (Finset.erase_inj S h1).mp h
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have hc : (S \ U).card = 1 := by
      rw [Finset.card_sdiff_of_subset hU.1, hU.2]
      have := hS.card_pos
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
    have hqS : q ∈ S := (Finset.mem_sdiff.mp (hq ▸ Finset.mem_singleton_self q)).1
    refine ⟨q, hqS, ?_⟩
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hx, hxS⟩
      by_contra hxU
      have : x ∈ S \ U := Finset.mem_sdiff.mpr ⟨hxS, hxU⟩
      rw [hq, Finset.mem_singleton] at this
      exact hx this
    · intro hxU
      refine ⟨?_, hU.1 hxU⟩
      rintro rfl
      have : x ∈ S \ U := hq ▸ Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).2 hxU
  · intro q hq; rfl
end GlobalTheory.FlagCurve
