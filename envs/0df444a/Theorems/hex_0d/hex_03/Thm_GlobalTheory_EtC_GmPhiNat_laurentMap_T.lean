-- Prove2me | Theorems.hex_0d.hex_03.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_T
-- name    : GlobalTheory.EtC.GmPhiNat.laurentMap_T
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:38.154213+00:00
-- url     : https://prove2.me/theorems/0d038db6-2d9c-576b-9595-d0194701276f
-- title:
--   Gm Phi Nat: laurent Map T
-- statement:
--   The Gm Phi Nat construction uses the laurent Map T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L20-L23

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.GmPhiNat

theorem GlobalTheory.EtC.GmPhiNat.laurentMap_T {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n : ℤ) :
    laurentMap f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by sorry
