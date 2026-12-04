-- Prove2me | Theorems.hex_43.hex_c4.Thm_GlobalTheory_ToricDistribution_pic_char_eq_finPart
-- name    : GlobalTheory.ToricDistribution.pic_char_eq_finPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:04.222144+00:00
-- url     : https://prove2.me/theorems/43c4efa0-9e52-5667-af4c-c14f89ddd3c7
-- title:
--   Toric Distribution: pic char eq fin Part
-- statement:
--   The Toric Distribution construction uses the pic char eq fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsHeckeLOfHasInf.lean#L58-L81

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
open GlobalTheory.Mem.TupHecke
variable {E : Type} [Field E] [NumberField E] {c : Ideal (OF E)} {n : ℕ}

theorem GlobalTheory.ToricDistribution.pic_char_eq_finPart (hc : c ≠ ⊥) (θ : PicO c →* ℂˣ) (ξ : HChar E) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (h : ∀ P ∉ S, ξ.UnrAt P ∧ θ (QuotientGroup.mk (unifAt P)) = ξ.val P) (y : (Af E)ˣ) :
    θ (QuotientGroup.mk y) = finPart ξ y := by sorry
