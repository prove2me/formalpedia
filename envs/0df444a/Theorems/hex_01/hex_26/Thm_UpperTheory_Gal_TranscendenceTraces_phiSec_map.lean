-- Prove2me | Theorems.hex_01.hex_26.Thm_UpperTheory_Gal_TranscendenceTraces_phiSec_map
-- name    : UpperTheory.Gal.TranscendenceTraces.phiSec_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:28:51.028027+00:00
-- url     : https://prove2.me/theorems/01260881-29c6-5735-8271-d5b7bb5b1869
-- title:
--   Transcendence Traces: phi Sec map
-- statement:
--   The Transcendence Traces construction uses the phi Sec map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PhiSecRes.lean#L98-L100

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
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
open scoped DirectSum Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)

theorem UpperTheory.Gal.TranscendenceTraces.phiSec_map {G G' : Shv R} (f : G ⟶ G') (U : Scheme.{0}) (x : DS p G U) :
    Sec.map ((phi p R).map f) (phiSec p G U x) = phiSec p G' U (DS.map p f U x) := by sorry
