-- Prove2me | Theorems.hex_07.hex_66.Thm_GlobalTheory_UnitVectorPerpCompare_conclusionAll_iff
-- name    : GlobalTheory.UnitVectorPerpCompare.conclusionAll_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:03:06.679174+00:00
-- url     : https://prove2.me/theorems/0766a37e-3031-5591-b3c2-b32493bfc182
-- title:
--   Unit Vector Perp Compare: conclusion All iff
-- statement:
--   The Unit Vector Perp Compare construction uses the conclusion All iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L59-L70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitVectorPerpCompare
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnitVectorPerpCompare.conclusionAll_iff (W : HSpace E) (M P Q : ℕ) :
    ((1 ≤ P → (∃ x : W.V, W.hD x x = 1) ∧
        ∀ x : W.V, W.hD x x = 1 → UnitVectorOrthogonal.HasComplement W x (M - 1) (P - 1) Q) ∧
      (1 ≤ Q → (∃ x : W.V, W.hD x x = -1) ∧
        ∀ x : W.V, W.hD x x = -1 → UnitVectorOrthogonal.HasComplement W x (M - 1) P (Q - 1))) ↔
    ∀ (β : E) (P' Q' : ℕ), SelfDualLatticeComplements.Step β P Q P' Q' →
      (∃ x : W.V, W.hD x x = β) ∧
        ∀ x : W.V, W.hD x x = β → SelfDualLatticeComplements.HasComplement W x (M - 1) P' Q' := by sorry
