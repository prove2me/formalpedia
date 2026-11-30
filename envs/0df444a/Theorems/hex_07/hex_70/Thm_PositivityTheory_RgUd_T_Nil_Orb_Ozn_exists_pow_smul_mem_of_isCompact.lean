-- Prove2me | Theorems.hex_07.hex_70.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_exists_pow_smul_mem_of_isCompact
-- name    : PositivityTheory.RgUd.T.Nil.Orb.Ozn.exists_pow_smul_mem_of_isCompact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:02:03.522133+00:00
-- url     : https://prove2.me/theorems/07708cb3-ec05-5148-b19f-e3e00213a5fa
-- title:
--   Ozn: exists pow smul mem of is Compact
-- statement:
--   The Ozn construction uses the exists pow smul mem of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/CompactPowers/ExistsPowSmulMemOfIsCompact.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/CompactPowers/ExistsPowSmulMemOfIsCompact.lean#L91-L99

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel Topology Filter Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.Orb.Ozn.exists_pow_smul_mem_of_isCompact {K : Set (Matrix (Fin n) (Fin n) k)} (hK : IsCompact K) :
    ∃ j : ℕ, ∀ M ∈ K, (ϖ k ^ j) • M ∈ ball n 1 := by sorry
