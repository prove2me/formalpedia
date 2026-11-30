-- Prove2me | Theorems.hex_03.hex_db.Thm_GlobalTheory_DetInv_charpoly_eq_of_intertwined
-- name    : GlobalTheory.DetInv.charpoly_eq_of_intertwined
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:57.940904+00:00
-- url     : https://prove2.me/theorems/03dbfc80-27dc-51c1-922b-53c91d85e81d
-- title:
--   Det Inv: charpoly eq of intertwined
-- statement:
--   The Det Inv construction uses the charpoly eq of intertwined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqOfIntertwined.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyEqOfIntertwined.lean#L7-L35

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIntertwined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.charpoly_eq_of_intertwined :
    ∀ (A : Type) [CommRing A] [IsDomain A] (h : ℕ) (μ : A) (F G X Y : Matrix (Fin h) (Fin h) A),
      μ ≠ 0 → G * F = μ • (1 : Matrix (Fin h) (Fin h) A) → F * X = Y * F →
        Y.charpoly = X.charpoly := by sorry
