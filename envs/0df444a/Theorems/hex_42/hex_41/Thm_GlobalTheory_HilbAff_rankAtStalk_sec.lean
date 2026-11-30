-- Prove2me | Theorems.hex_42.hex_41.Thm_GlobalTheory_HilbAff_rankAtStalk_sec
-- name    : GlobalTheory.HilbAff.rankAtStalk_sec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:25.217822+00:00
-- url     : https://prove2.me/theorems/42418e8a-b9cb-4b4c-9ec6-be261ac02bde
-- title:
--   Hilb Aff: rank At Stalk sec
-- statement:
--   The Hilb Aff construction uses the rank At Stalk sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsRankAtStalk.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertSectionsRankAtStalk.lean#L16-L33

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_4f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.rankAtStalk_sec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ)
    (Z : Scheme.{0}) (y : (functor A B r).obj (op Z)) (W : Z.affineOpens)
    (P : PrimeSpectrum Γ(Z, W)) : Module.rankAtStalk (Sec A B y W) P = r := by sorry
