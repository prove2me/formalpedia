-- Prove2me | Theorems.hex_37.hex_c6.Thm_GlobalTheory_IsAmpleLB_eventually_exists_mem_nonzeroLocus_le
-- name    : GlobalTheory.IsAmpleLB.eventually_exists_mem_nonzeroLocus_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:55.693124+00:00
-- url     : https://prove2.me/theorems/37c6a4e8-2b26-5a43-ac38-5eb96cc6c429
-- title:
--   Is Ample LB: eventually exists mem nonzero Locus le
-- statement:
--   The Is Ample LB construction uses the eventually exists mem nonzero Locus le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L501-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L501-L518

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]

theorem GlobalTheory.IsAmpleLB.eventually_exists_mem_nonzeroLocus_le (h : IsAmpleLB L) (hM : M.IsLB) {x : X}
    {U : X.Opens} (hx : x ∈ U) : ∀ᶠ n : ℤ in atTop, ∀ (N : LB X) (hN : N.IsLB),
      cls N hN = cls M hM + n • cls L h.isLB → ∃ t : N.Sec, x ∈ nonzeroLocus t ∧ nonzeroLocus t ≤ U := by sorry
