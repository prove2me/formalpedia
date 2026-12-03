-- Prove2me | Theorems.hex_08.hex_cf.Thm_GlobalTheory_Formalism_L2_Col_HostOk_conjK
-- name    : GlobalTheory.Formalism.L2.Col.HostOk.conjK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:17:23.350352+00:00
-- url     : https://prove2.me/theorems/08cf9ef3-6e24-5373-80c8-8bc7e29aa5de
-- title:
--   Host Ok: conj K
-- statement:
--   The Host Ok construction uses the conj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivOfMem.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivOfMem.lean#L60-L62

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.FrobeniusOrbits
open _root_.Formalism.L2.DIV
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open GlobalTheory.Formalism.L2.Col.HostOk
variable {R : Ranks} {H : _root_.Formalism.BasicNotions.Host R} (T : Frame H)
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : H.EQ ≤ LL)

theorem GlobalTheory.Formalism.L2.Col.HostOk.conjK : ∃ σ₀ : (hostFields H.toHostRaw ι LL hE).K →+* ℂ, ∀ x : (hostFields H.toHostRaw ι LL hE).K,
    σ₀ (star x) = starRingEnd ℂ (σ₀ x) := by sorry
