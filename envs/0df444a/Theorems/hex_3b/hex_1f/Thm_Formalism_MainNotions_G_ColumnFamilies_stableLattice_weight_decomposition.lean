-- Prove2me | Theorems.hex_3b.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_stableLattice_weight_decomposition
-- name    : Formalism.MainNotions.G.ColumnFamilies.stableLattice_weight_decomposition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:48:31.150983+00:00
-- url     : https://prove2.me/theorems/3b1fd1d9-1757-58dc-a6fa-8369dee2fa80
-- title:
--   Column Families: stable Lattice weight decomposition
-- statement:
--   The Column Families construction uses the stable Lattice weight decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L144-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L144-L175

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.ColumnFamilies.stableLattice_weight_decomposition [CharZero (KK O)] (E : GLOps n (KK O) V) (hE : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (M : Submodule O V) (hM : UZStable (O := O) E M) {x : V} (hx : x ∈ M) :
    ∃ f : (Fin n → ℤ) →₀ V, (∀ nu, f nu ∈ weightSp E nu) ∧ (∀ nu, f nu ∈ M) ∧ x = ∑ nu ∈ f.support, f nu := by sorry
