-- Prove2me | Theorems.hex_46.hex_fd.Thm_GlobalTheory_LocAzumaya_exists_den_coords
-- name    : GlobalTheory.LocAzumaya.exists_den_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:55.046781+00:00
-- url     : https://prove2.me/theorems/46fde96c-f65a-5459-a381-ab4e882d945c
-- title:
--   Loc Azumaya: exists den coords
-- statement:
--   The Loc Azumaya construction uses the exists den coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderTensorPadicIsAzumayaAlmostAll.lean#L14-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderTensorPadicIsAzumayaAlmostAll.lean#L14-L48

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood Module
open GlobalTheory GlobalTheory.LocAzumaya

theorem GlobalTheory.LocAzumaya.exists_den_coords : ∀ (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] (Λ : Subring B),
    Module.Finite ℤ Λ → ∀ (ι : Type) [Fintype ι] (e : Module.Basis ι F B),
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ Λ, ∀ k, IsIntegral ℤ ((D : F) * e.repr x k) := by sorry
