-- Prove2me | Theorems.hex_0a.hex_c2.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_pow_p_pow
-- name    : GroundTheory.PAdicHodge.iterate_frobSymm_pow_p_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:59:50.252055+00:00
-- url     : https://prove2.me/theorems/0ac2eb78-c3b6-4c64-a067-b6cb2f6ce05a
-- title:
--   PAdic Hodge: iterate frob Symm pow p pow
-- statement:
--   The PAdic Hodge construction uses the iterate frob Symm pow p pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRTGalois.lean#L100-L104

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)

theorem GroundTheory.PAdicHodge.iterate_frobSymm_pow_p_pow (x : 𝒪♭) (n : ℕ) : (φi^[n] x) ^ p ^ n = x := by sorry
