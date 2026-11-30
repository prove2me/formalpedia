-- Prove2me | Theorems.hex_35.hex_27.Thm_GlobalTheory_ShapeNeg_Shape_card_ker_prod
-- name    : GlobalTheory.ShapeNeg.Shape.card_ker_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:46.824474+00:00
-- url     : https://prove2.me/theorems/35277c80-9a09-5c4b-b543-e03353b80643
-- title:
--   Shape: card ker prod
-- statement:
--   The Shape construction uses the card ker prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionShapeOfTorsionCounts.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionShapeOfTorsionCounts.lean#L45-L58

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg GlobalTheory.ShapeNeg.Shape
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ShapeNeg.Shape.card_ker_prod [Finite (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {H : Type} [AddCommGroup H] [Module O H] {a : ℕ} {F : Type} [AddCommGroup F] [Module O F]
    (φ : H ≃ₗ[O] (Fin a → Formalism.NG.KO O) × F) (n : ℕ) :
    Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : H →ₗ[O] H)) =
      (Nat.card (IsLocalRing.ResidueField O) ^ n) ^ a *
        Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : F →ₗ[O] F)) := by sorry
