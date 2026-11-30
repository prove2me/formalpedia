-- Prove2me | solution 1 for GlobalTheory.LocDualInt.contAction_toZModRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:04:08.163393+00:00
-- url     : https://prove2.me/submissions/17e5a7e7-d688-4614-8de2-8de3dca119d0

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LocDualInt
variable {R G H Q : Type*} [CommRing R] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [AddCommGroup Q] [Module R Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousConstSMul R Q] (m : ℕ) [Module (ZMod m) Q]
  [ContinuousConstSMul (ZMod m) Q]
namespace GlobalTheory.LocDualInt
theorem _root_.solution (τ : Representation R H Q) (hτ : ContAction τ) :
    ContAction (toZModRep m τ) := hτ
end GlobalTheory.LocDualInt
