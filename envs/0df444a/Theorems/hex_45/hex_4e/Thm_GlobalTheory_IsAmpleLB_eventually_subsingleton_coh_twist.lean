-- Prove2me | Theorems.hex_45.hex_4e.Thm_GlobalTheory_IsAmpleLB_eventually_subsingleton_coh_twist
-- name    : GlobalTheory.IsAmpleLB.eventually_subsingleton_coh_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:10.928268+00:00
-- url     : https://prove2.me/theorems/454eb5da-9748-5cc9-b50f-87b48cc7f5d5
-- title:
--   Is Ample LB: eventually subsingleton coh twist
-- statement:
--   The Is Ample LB construction uses the eventually subsingleton coh twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallySubsingletonCohTwistZOfIsProjOver.lean#L403-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallySubsingletonCohTwistZOfIsProjOver.lean#L403-L405

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_4b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteGrCechHomology
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_8d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSaturationOfPowSmulMem
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.ProjSpace (secRatio)
open GlobalTheory
open QCoh Twist ProjSpace CechPic
variable {R : Type} [CommRing R] {X : Scheme.{0}} [Algebra R Γ(X, ⊤)] {f : X ⟶ Sp R}
  (hf : ∀ r, algebraMap R Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
include hf
variable [IsNoetherianRing R] (F : X.Modules) [IsFiniteQC F]

theorem GlobalTheory.IsAmpleLB.eventually_subsingleton_coh_twist [IsProper f] {L : LB X} (h : IsAmpleLB L) :
    ∀ᶠ n : ℕ in atTop, ∀ p, 0 < p → Subsingleton (coh (twist F (lbPow L n)) p) := by sorry
