-- Prove2me | Theorems.hex_2b.hex_4d.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_decomp
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.exists_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:55:47.824051+00:00
-- url     : https://prove2.me/theorems/2b4d40df-1304-5eba-9558-239b53563416
-- title:
--   Hgt: exists decomp
-- statement:
--   The Hgt construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L297-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L297-L439

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.exists_decomp (ϖ : O) (hϖ : Irreducible ϖ) (w : Lˣ) (hw : (w : L) = algebraMap O L ϖ)
    (κ : GL (Ix n) O) :
    ∃ (a : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L) (κ₂ : GL (Ix n) O) (dd : GL (Fin n) L) (u : Oˣ),
      Matrix.GeneralLinearGroup.det dd =
        Units.map (algebraMap O L).toMonoidHom u * w ^ (dBlk (resK κ)).rank ∧
      inL κ * (tauM w)⁻¹ = pM a dd⁻¹ b * inL κ₂ := by sorry
