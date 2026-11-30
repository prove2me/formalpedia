-- Prove2me | Theorems.hex_44.hex_25.Thm_GlobalTheory_UnimodTransvect_reach_last_one
-- name    : GlobalTheory.UnimodTransvect.reach_last_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:13.303127+00:00
-- url     : https://prove2.me/theorems/44256d2c-feb1-579c-bafa-79d053243b5f
-- title:
--   Unimod Transvect: reach last one
-- statement:
--   The Unimod Transvect construction uses the reach last one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean#L52-L64

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
open GlobalTheory GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
variable {n : ℕ}

theorem GlobalTheory.UnimodTransvect.reach_last_one (w : Fin (n + 1) → R) (c : Fin n → R)
    (hc : ∑ i, c i * w i.castSucc = 1) :
    ∃ g : GL (Fin (n + 1)) R, ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ w) (Fin.last n) = 1 := by sorry
