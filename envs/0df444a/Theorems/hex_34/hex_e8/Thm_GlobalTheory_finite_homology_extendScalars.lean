-- Prove2me | Theorems.hex_34.hex_e8.Thm_GlobalTheory_finite_homology_extendScalars
-- name    : GlobalTheory.finite_homology_extendScalars
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:06:51.142873+00:00
-- url     : https://prove2.me/theorems/34e84293-f44b-53c8-b16a-b80f502f0040
-- title:
--   Global Theory: finite homology extend Scalars
-- statement:
--   The Global Theory construction uses the finite homology extend Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L500-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L500-L506

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

theorem GlobalTheory.finite_homology_extendScalars (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
    [Module.Finite R (K.X i)] (A : Type w) [CommRing A] [IsNoetherianRing A] [Algebra R A] :
    Module.Finite A
      ((((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex c).obj K).homology i) := by sorry
