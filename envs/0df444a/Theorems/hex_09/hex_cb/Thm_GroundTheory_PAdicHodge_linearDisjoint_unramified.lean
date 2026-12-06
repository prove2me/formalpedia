-- Prove2me | Theorems.hex_09.hex_cb.Thm_GroundTheory_PAdicHodge_linearDisjoint_unramified
-- name    : GroundTheory.PAdicHodge.linearDisjoint_unramified
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:52:11.68657+00:00
-- url     : https://prove2.me/theorems/09cbc912-52e5-5936-9658-3ee970b09def
-- title:
--   PAdic Hodge: linear Disjoint unramified
-- statement:
--   The PAdic Hodge construction uses the linear Disjoint unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L62-L81

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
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
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GroundTheory.PAdicHodge.linearDisjoint_unramified [FiniteDimensional ℚ_[p] K] :
    (unramifiedOver K ⊓ IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p)).LinearDisjoint K := by sorry
