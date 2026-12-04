-- Prove2me | Theorems.hex_36.hex_da.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_moveBy_mul
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.moveBy_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:15.50107+00:00
-- url     : https://prove2.me/theorems/36dab9f4-1e37-5085-a943-ff0fa4178f01
-- title:
--   Lattice Normal Form Unipotent: move By mul
-- statement:
--   The Lattice Normal Form Unipotent construction uses the move By mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L217-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L217-L220

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.moveBy_mul (g n : Y ≃ₗ[F] Y) (Λ : Submodule O Y) : moveBy (g * n) Λ = moveBy g (moveBy n Λ) := by sorry
