-- Prove2me | Theorems.hex_04.hex_bc.Thm_GlobalTheory_CompanionTheory_HeckeMult_one_cc
-- name    : GlobalTheory.CompanionTheory.HeckeMult.one_cc
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:26:32.320643+00:00
-- url     : https://prove2.me/theorems/04bc06ad-fb90-45f4-a99a-0989958bebf5
-- title:
--   Hecke Mult: one cc
-- statement:
--   The Hecke Mult construction uses the one cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUpperLower.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUpperLower.lean#L44-L47

import Mathlib
import Definitions.hex_db.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUpperLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.HeckeMult.one_cc {n : ℕ} (i j : Fin n) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc
      = (1 : Matrix (Fin n) (Fin n) R) i j := by sorry
