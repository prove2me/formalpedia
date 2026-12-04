-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.subsingleton_coh_of_dim_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:50:44.16173+00:00
-- url     : https://prove2.me/submissions/dcf3fdb6-5b8e-464d-92fd-db3f12eead8f

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_a7.hex_c9.Thm_GlobalTheory_IsAmpleLB_subsingleton_coh_of_support_subset
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_IsAmpleLB_noetherianSpace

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
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution [IsLocallyNoetherian X] (h : IsAmpleLB L)
    (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (hn : topologicalKrullDim X < n) :
    Subsingleton (coh F n) :=
  have := h.noetherianSpace
  h.subsingleton_coh_of_support_subset F isClosed_univ (Set.subset_univ _)
    ((topologicalKrullDim_subspace_le X _).trans_lt hn)
end IsAmpleLB
end GlobalTheory
