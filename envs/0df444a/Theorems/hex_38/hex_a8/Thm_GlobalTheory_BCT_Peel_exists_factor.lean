-- Prove2me | Theorems.hex_38.hex_a8.Thm_GlobalTheory_BCT_Peel_exists_factor
-- name    : GlobalTheory.BCT.Peel.exists_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:22.742317+00:00
-- url     : https://prove2.me/theorems/38a82195-3637-5362-95f2-68ece2e6b260
-- title:
--   Peel: exists factor
-- statement:
--   The Peel construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L118-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L118-L168

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {H X W : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.BCT.Peel.exists_factor (σ : Representation ℂ H W) [σ.IsIrreducible] (τ : Representation ℂ H X) {ι : Type} [Fintype ι]
    (s : ι → σ.IntertwiningMap τ) (p : ι → τ.IntertwiningMap σ)
    (hps : ∀ i i' w, (p i).toLinearMap ((s i').toLinearMap w) = if i' = i then w else 0)
    (hp : ∀ x, (∀ i, (p i).toLinearMap x = 0) → x = 0) (K : Subgroup H) [Module.Finite ℂ (fixed σ K)]
    [Module.Finite ℂ (fixed τ K)] (h0 : fixed σ K ≠ ⊥) (B : τ.IntertwiningMap τ) :
    ∃ t : ℂ, ∀ (A : X →ₗ[ℂ] X) (a : W →ₗ[ℂ] W), (∀ v ∈ fixed σ K, a v ∈ fixed σ K) →
      (∀ i w, A ((s i).toLinearMap w) = (s i).toLinearMap (a w)) →
      trOn (fixed τ K) (A ∘ₗ B.toLinearMap) = t * trOn (fixed σ K) a := by sorry
