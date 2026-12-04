-- Prove2me | solution 1 for GlobalTheory.isFiniteLength_of_isArtinianRing_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:49.862271+00:00
-- url     : https://prove2.me/submissions/30a8e3d1-4d62-412d-8384-a599ec74ef69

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
namespace GlobalTheory
theorem _root_.solution {A M : Type*} [CommRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [IsArtinianRing (A ⧸ Module.annihilator A M)] : IsFiniteLength A M := by
  have h : Module.IsTorsionBySet A M (Module.annihilator A M) := fun m a =>
    Module.mem_annihilator.1 a.2 m
  letI := h.module
  haveI : Module.Finite (A ⧸ Module.annihilator A M) M := .of_restrictScalars_finite A _ _
  exact isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance,
    isArtinian_of_surjective_algebraMap (R := A ⧸ Module.annihilator A M)
      Ideal.Quotient.mk_surjective⟩
end GlobalTheory
