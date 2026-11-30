-- Prove2me | Theorems.hex_34.hex_08.Thm_GlobalTheory_SimBound_valued_snd_eq_one
-- name    : GlobalTheory.SimBound.valued_snd_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:00.207661+00:00
-- url     : https://prove2.me/theorems/34083e67-5527-5f6a-a1bf-dc575332bfba
-- title:
--   Sim Bound: valued snd eq one
-- statement:
--   The Sim Bound construction uses the valued snd eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L70-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeFactorFormGroupBoundedOfTestSupport.lean#L70-L110

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound

theorem GlobalTheory.SimBound.valued_snd_eq_one {p : ℕ} [Fact p.Prime] (G : HTGroup p) (K : Subgroup G.GAf)
    (hK : IsCompact (K : Set G.GAf)) (w : AwayP p) {k : G.GAf} (hk : k ∈ K) :
    Valued.v (AfP.eval w (((k : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p)) = 1 := by sorry
