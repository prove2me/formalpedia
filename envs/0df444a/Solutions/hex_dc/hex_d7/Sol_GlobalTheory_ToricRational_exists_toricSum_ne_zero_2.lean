-- Prove2me | solution 2 for GlobalTheory.ToricRational.exists_toricSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:14.635864+00:00
-- url     : https://prove2.me/submissions/20b3484b-f196-4511-bb30-5d114e115436

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_03.hex_a4.Thm_GlobalTheory_CMVal_ObjModel_exists_isHeckeL
import Theorems.hex_af.hex_a9.Thm_GlobalTheory_CMVal_heckeL_ne_zero_nat
import Theorems.hex_26.hex_bc.Thm_GlobalTheory_ToricDistribution_exists_isHeckeL
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_ToricDistribution_exists_isHeckeL_of_hasInf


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
theorem _root_.solution (hL : ToricSumFormula) (hU : UnramFin H.E) (hD : IsHostDatum H φ s κ 𝔣 χ) :
    ∃ T₀, IsToricSum φ s κ (condQ 𝔣 ∅) χ T₀ ∧ T₀ ≠ 0 := by
  have : IsCMField H.E := H.isCMField_hostE
  have hQ : IsFinSetSplitPlacesCoprimeConductor 𝔣 ∅ := fun _ h => absurd h (Finset.notMem_empty _)
  obtain ⟨Λ, hΛ⟩ := exists_isHeckeL hD.2.2.2.2.1 hQ hD.2.2.2.2.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hD.2.2.2.2.1.2.1
  obtain ⟨P₀, -⟩ := (hD.2.2.2.2.1.2.2 ⟨M, hM.isPrime, fun h => hD.2.2.2.2.1.1 (le_bot_iff.1 (h ▸ hle))⟩
    (Ideal.dvd_iff_le.2 hle)).1
  refine ⟨_, hL _ I φ hD.1 s κ 𝔣 ∅ χ (fun _ => P₀) Λ hU hD.2.2.1 hD.2.2.2.2.1 hQ hD.2.2.2.2.2
    (fun _ h => absurd h (Finset.notMem_empty _)) hΛ, ?_⟩
  rw [Finset.filter_empty, Finset.prod_empty, mul_one]
  refine heckeL_ne_zero_nat exists_isHeckeL_of_hasInf H.E I φ hD.1 _ χ Λ s hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1 (fun i => ?_) hΛ hD.2.2.1
  have := hD.2.2.1
  omega
end GlobalTheory.ToricRational
