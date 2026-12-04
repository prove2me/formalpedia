-- Prove2me | solution 1 for GlobalTheory.HeightCounting.LabConjModel.mem_Ine_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:08.138088+00:00
-- url     : https://prove2.me/submissions/5657baa3-e522-4aee-a840-c991fc139534

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
import Theorems.hex_89.hex_70.Thm_GlobalTheory_HeightCounting_LabConjModel_val_lt_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
variable {Ω : Type} [Field Ω]
variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]
namespace GlobalTheory.HeightCounting.LabConjModel
theorem _root_.solution {A B : ValuationSubring Ω} (c : Ω ≃+* Ω) (hc : ∀ x, x ∈ A ↔ c x ∈ B) {t γ : G E Ω}
    (hγ : ∀ x, γ (c x) = c (t x)) (ht : t ∈ Ine (F := E) A) : γ ∈ Ine (F := E) B := by
  have key : ∀ y, γ y ∈ B ↔ y ∈ B := fun y => by
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [hγ, ← hc, ← hc, apply_mem_iff_of_mem_Dec ht.1]
  refine ⟨?_, fun y hy => ?_⟩
  · show γ • B = B
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, ← key, mul_inv_apply]
  · obtain ⟨x, rfl⟩ := c.surjective y
    rw [hγ, ← map_sub, val_lt_iff c hc]
    exact ht.2 x ((A.valuation_le_one_iff x).2 ((hc x).2 ((B.valuation_le_one_iff _).1 hy)))
end GlobalTheory.HeightCounting.LabConjModel
