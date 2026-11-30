-- Prove2me | Theorems.hex_3d.hex_97.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_C
-- name    : GlobalTheory.EtC.GmPhiNat.laurentMap_C
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:38.460014+00:00
-- url     : https://prove2.me/theorems/3d97d221-1670-5d59-9b2f-b61cf0e5ef89
-- title:
--   Gm Phi Nat: laurent Map C
-- statement:
--   The Gm Phi Nat construction uses the laurent Map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L14-L18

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

theorem GlobalTheory.EtC.GmPhiNat.laurentMap_C {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (laurentMap f).comp (LaurentPolynomial.C : A →+* LaurentPolynomial A) = (LaurentPolynomial.C : B →+* LaurentPolynomial B).comp f := by sorry
