-- Prove2me | Theorems.hex_2b.hex_dd.Thm_LateralTheory_EtaleFoundations_stD_low
-- name    : LateralTheory.EtaleFoundations.stD_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:23.537382+00:00
-- url     : https://prove2.me/theorems/2bdd28c8-0c8a-577c-91a9-c4feac5ce67b
-- title:
--   Etale Foundations: st D low
-- statement:
--   The Etale Foundations construction uses the st D low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean#L89-L103

import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
import Definitions.hex_a6.hex_49.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.stD_low {R : Type} [CommRing R] (C J : Cx R) (U : Scheme.{0}) (w w' : ℤ) (h : w + 1 = w') (n : ℤ)
    (y : Tens C J U w) (hy : ∀ p : ({p : ℤ × ℤ // p.1 + p.2 = w}), n < p.1.1 → y p = 0) :
    ∀ q : ({p : ℤ × ℤ // p.1 + p.2 = w'}), n + 1 < q.1.1 → stD C J U w w' h y q = 0 := by sorry
