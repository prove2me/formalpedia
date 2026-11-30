-- Prove2me | Theorems.hex_46.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_normAt_mul_inv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.normAt_mul_inv_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:46:16.266265+00:00
-- url     : https://prove2.me/theorems/46dfaf6a-936d-4879-a262-7292f5b73b20
-- title:
--   Cell: norm At mul inv mem
-- statement:
--   The Cell construction uses the norm At mul inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalizedMinorExtends.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormalizedMinorExtends.lean#L33-L43

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_d6.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.normAt_mul_inv_mem {F : Type} [Field F] (O : Subring F) {n r : ℕ} (Y : Matrix (Fin n) (Fin r) F)
    (m : ℕ) (hm : m ≤ r) (J : Fin m → Fin n) (hJ : NormAt O Y m hm J) (i : Fin n) (j : Fin m) :
    (Y.submatrix id (Fin.castLE hm) * (Y.submatrix J (Fin.castLE hm))⁻¹) i j ∈ O := by sorry
