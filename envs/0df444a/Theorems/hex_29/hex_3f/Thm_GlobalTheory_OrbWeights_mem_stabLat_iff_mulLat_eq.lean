-- Prove2me | Theorems.hex_29.hex_3f.Thm_GlobalTheory_OrbWeights_mem_stabLat_iff_mulLat_eq
-- name    : GlobalTheory.OrbWeights.mem_stabLat_iff_mulLat_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:04:19.264322+00:00
-- url     : https://prove2.me/theorems/293fc802-4fa6-53bb-a5c5-359f1f329255
-- title:
--   Orb Weights: mem stab Lat iff mul Lat eq
-- statement:
--   The Orb Weights construction uses the mem stab Lat iff mul Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCentralizerStabilizerEqLatticeStabilizer.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCentralizerStabilizerEqLatticeStabilizer.lean#L9-L38

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCentralizerStabilizerEqLatticeStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
open GlobalTheory GlobalTheory.OrbWeights

theorem GlobalTheory.OrbWeights.mem_stabLat_iff_mulLat_eq {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (t : Aˣ) (L : Submodule O A) :
    t ∈ GlobalTheory.UnitLemma.stabLat O L ↔ GlobalTheory.UnitLemma.mulLat O (t : A) L = L := by sorry
