-- Prove2me | Theorems.hex_1a.hex_e2.Thm_PositivityTheory_EqVol_mem_conjBy
-- name    : PositivityTheory.EqVol.mem_conjBy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:29.960155+00:00
-- url     : https://prove2.me/theorems/1ae2003a-0ede-56ad-b571-0d1eec817c23
-- title:
--   Eq Vol: mem conj By
-- statement:
--   The Eq Vol construction uses the mem conj By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InclAdInjective.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InclAdInjective.lean#L51-L57

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct

theorem PositivityTheory.EqVol.mem_conjBy {G : Type} [Group G] {g x : G} {K : Subgroup G} : x ∈ conjBy g K ↔ g⁻¹ * x * g ∈ K := by sorry
