-- Prove2me | solution 1 for GlobalTheory.TameQuot.mem_Ine_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:27.866547+00:00
-- url     : https://prove2.me/submissions/f1d9356f-cf03-4c28-ad2a-7360bac4e2e0

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {τ : G F Ω} (hτ : τ ∈ Dec (F := F) A)
    (h : ∀ b : IntCl F Ω, A.valuation (τ b - b) < 1) : τ ∈ Ine (F := F) A := by
  refine ⟨hτ, fun x hx => ?_⟩
  obtain ⟨s, t, hs, ht, hs1, e⟩ := exists_den F A hx
  have h1 : A.valuation (τ s - s) < 1 := h ⟨s, hs.tower_top⟩
  have h2 : A.valuation (τ t - t) < 1 := h ⟨t, ht.tower_top⟩
  have h3 : A.valuation (τ s) = 1 := by
    rw [← hs1]; exact Valuation.map_eq_of_sub_lt _ (by rwa [hs1])
  have e1 : τ s * (τ x - x) = (τ t - t) - (τ s - s) * x := by rw [← e, map_mul]; ring
  have h4 : A.valuation (τ s * (τ x - x)) < 1 := by
    rw [e1]
    refine Valuation.map_sub_lt _ h2 ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hx) h1
  rwa [map_mul, h3, one_mul] at h4
end GlobalTheory.TameQuot
