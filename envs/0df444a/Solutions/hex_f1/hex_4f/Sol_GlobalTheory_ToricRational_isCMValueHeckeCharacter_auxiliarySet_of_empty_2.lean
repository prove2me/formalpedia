-- Prove2me | solution 2 for GlobalTheory.ToricRational.isCMValueHeckeCharacter_auxiliarySet_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:18.96442+00:00
-- url     : https://prove2.me/submissions/8f7a737c-d0a1-4374-981d-8aa56042a398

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
namespace GlobalTheory.ToricRational
theorem _root_.solution {E : Type} [Field E] [NumberField E] {φ : I → E →+* ℂ} {𝔣 : Ideal (OF E)} {χ : HChar E}
    {Q : Finset (HeightOneSpectrum (OF E))} (hQ : IsFinSetSplitPlacesCoprimeConductor 𝔣 Q) (h : IsValChar φ s κ 𝔣 ∅ χ) : IsValChar φ s κ 𝔣 Q χ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun v P hP => ⟨fun hv => ?_, fun _ => (h.2.2.2 v P hP).2 (Finset.notMem_empty v)⟩⟩
  refine ((h.2.2.2 v P hP).2 (Finset.notMem_empty v) 1).2 ?_
  rw [expIn, multiplicity_eq_zero.2 (hQ v hv).2]
  exact zero_le_one
end GlobalTheory.ToricRational
