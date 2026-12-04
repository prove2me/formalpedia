-- Prove2me | Theorems.hex_44.hex_df.Thm_GlobalTheory_ToricRational_condQ_ne_bot
-- name    : GlobalTheory.ToricRational.condQ_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:37:41.49493+00:00
-- url     : https://prove2.me/theorems/44df6f89-59a6-5d49-8806-dd6d0519afd8
-- title:
--   Toric Rational: cond Q ne bot
-- statement:
--   The Toric Rational construction uses the cond Q ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCMValueHeckeCharacterAuxiliarySetOfEmpty.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCMValueHeckeCharacterAuxiliarySetOfEmpty.lean#L58-L59

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {R : Ranks} {H : Host R} {I : Type} [Fintype I] {φ : I → H.E →+* ℂ} {s : ℕ} {κ : I → ℕ} {𝔣 : Ideal (OF H.E)} {χ : HChar H.E}

theorem GlobalTheory.ToricRational.condQ_ne_bot {E : Type} [Field E] [NumberField E] {𝔣 : Ideal (OF E)} (h : 𝔣 ≠ ⊥) (Q : Finset (HeightOneSpectrum (OF E))) :
    condQ 𝔣 Q ≠ ⊥ := by sorry
