-- Prove2me | Theorems.hex_02.hex_46.Thm_GlobalTheory_length_coh_zero_eq_sum
-- name    : GlobalTheory.length_coh_zero_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:58.710293+00:00
-- url     : https://prove2.me/theorems/02467c52-a43a-589c-9bb8-89b4a2950597
-- title:
--   Global Theory: length coh zero eq sum
-- statement:
--   The Global Theory construction uses the length coh zero eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L403-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L403-L424

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{u}} {F : X.Modules}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable [IsLocallyNoetherian X] [IsFiniteQC F]

theorem GlobalTheory.length_coh_zero_eq_sum [CompactSpace X] (h : suppDim F ≤ 0) :
    Module.length R (coh F 0) = ∑ x ∈ (finite_support_of_suppDim_le_zero h).toFinset,
      Module.length (X.presheaf.stalk x) (F.presheaf.stalk x :) *
        (letI := residueFieldAlgebraOver R x; Module.length R (X.residueField x)) := by sorry
