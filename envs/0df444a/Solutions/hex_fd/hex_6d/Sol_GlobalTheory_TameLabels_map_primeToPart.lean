-- Prove2me | solution 1 for GlobalTheory.TameLabels.map_primeToPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:37:07.614234+00:00
-- url     : https://prove2.me/submissions/3217410a-0958-41a6-b8f5-b7bf2441204a

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Theorems.hex_90.hex_05.Thm_GlobalTheory_TameRed_part_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameLabels
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.TameLabels
theorem _root_.solution {M k : Type} [Monoid M] [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (ι : M →* k)
    {x : M} (hx : IsOfFinOrder x) : ι (Formalism.CyclotomicNorms.primeToPart l x) = ι x := by
  obtain ⟨a, -, -, -, -, h⟩ := GlobalTheory.TameRed.part_spec (Fact.out : l.Prime) hx
  have h1 : (ι (Formalism.CyclotomicNorms.primeToPart l x) - ι x) ^ (l ^ a) = 0 := by
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.1 h1)
end GlobalTheory.TameLabels
