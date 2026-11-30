-- Prove2me | Theorems.hex_39.hex_2a.Thm_GlobalTheory_ringKrullDim_stalk_nonpos_of_specializes_of_ne
-- name    : GlobalTheory.ringKrullDim_stalk_nonpos_of_specializes_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:25.028114+00:00
-- url     : https://prove2.me/theorems/392a314f-dc4c-4bf3-bfd3-16ad45c2953e
-- title:
--   Global Theory: ring Krull Dim stalk nonpos of specializes of ne
-- statement:
--   The Global Theory construction uses the ring Krull Dim stalk nonpos of specializes of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KrullDimGenerizationDrop.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KrullDimGenerizationDrop.lean#L6-L42

import Mathlib
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimGenerizationDrop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open GlobalTheory

theorem GlobalTheory.ringKrullDim_stalk_nonpos_of_specializes_of_ne (X : Scheme.{0}) (q η : X) (hsp : η ⤳ q)
    (hne : η ≠ q) (hq : ringKrullDim (X.presheaf.stalk q) ≤ 1) :
    ringKrullDim (X.presheaf.stalk η) ≤ 0 := by sorry
