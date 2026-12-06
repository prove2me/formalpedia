-- Prove2me | Theorems.hex_45.hex_01.Thm_GlobalTheory_HeckeFinTriv_valued_natCast_le_of_dvd
-- name    : GlobalTheory.HeckeFinTriv.valued_natCast_le_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:56:50.878384+00:00
-- url     : https://prove2.me/theorems/450185b5-f1e3-5a02-ad1f-6782a8255f10
-- title:
--   Hecke Fin Triv: valued nat Cast le of dvd
-- statement:
--   The Hecke Fin Triv construction uses the valued nat Cast le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealSubfieldHeckeCharFinitePartEqOne.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealSubfieldHeckeCharFinitePartEqOne.lean#L20-L24

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_ec.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealSubfieldHeckeCharFinitePartEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj finiteCompletionMap)
open GlobalTheory GlobalTheory.HeckeFinTriv

theorem GlobalTheory.HeckeFinTriv.valued_natCast_le_of_dvd {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {M N : ℕ}
    (h : M ∣ N) : Valued.v (N : v.adicCompletion K) ≤ Valued.v (M : v.adicCompletion K) := by sorry
