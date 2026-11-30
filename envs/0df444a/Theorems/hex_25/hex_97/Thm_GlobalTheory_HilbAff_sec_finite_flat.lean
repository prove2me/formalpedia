-- Prove2me | Theorems.hex_25.hex_97.Thm_GlobalTheory_HilbAff_sec_finite_flat
-- name    : GlobalTheory.HilbAff.sec_finite_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:25.283477+00:00
-- url     : https://prove2.me/theorems/259783ef-debb-4764-b8d4-60004231850e
-- title:
--   Hilb Aff: sec finite flat
-- statement:
--   The Hilb Aff construction uses the sec finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsFiniteFlat.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsFiniteFlat.lean#L7-L18

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_97.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsFiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.sec_finite_flat (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ)
    (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W : Z.affineOpens) :
    Module.Finite Γ(Z, W) (GlobalTheory.HilbAff.Sec A B y W) ∧ Module.Flat Γ(Z, W) (GlobalTheory.HilbAff.Sec A B y W) := by sorry
