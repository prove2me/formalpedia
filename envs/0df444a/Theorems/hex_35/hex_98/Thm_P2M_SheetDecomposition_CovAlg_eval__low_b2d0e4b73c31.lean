-- Prove2me | Theorems.hex_35.hex_98.Thm_P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31
-- name    : P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:58.488596+00:00
-- url     : https://prove2.me/theorems/35982d4b-92bf-48d3-a665-c12f360320f2
-- title:
--   P2 M Sheet Decomposition Cov Alg eval  low b2d0e4b73c31: P2 M Sheet Decomposition Cov Alg eval  low b2d0e4b73c31
-- statement:
--   The P2 M Sheet Decomposition Cov Alg eval  low b2d0e4b73c31 construction uses the P2 M Sheet Decomposition Cov Alg eval  low b2d0e4b73c31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L17-L19

import Mathlib
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovAlg
open Polynomial

theorem P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31 {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (a : Fin d → R) (f : R →+* S) (x : S) :
    eval₂ f x (low a) = ∑ j, f (a j) * x ^ (j : ℕ) := by sorry

alias «SheetDecomposition».«CovAlg».«eval₂_low» := P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31
