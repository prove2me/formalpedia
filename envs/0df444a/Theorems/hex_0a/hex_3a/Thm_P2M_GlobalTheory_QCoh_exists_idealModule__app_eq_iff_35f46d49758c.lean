-- Prove2me | Theorems.hex_0a.hex_3a.Thm_P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_35f46d49758c
-- name    : P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_35f46d49758c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:31.590738+00:00
-- url     : https://prove2.me/theorems/0a3a6102-0b68-5441-97da-b9682258ee6f
-- title:
--   P2 M Global Theory QCoh exists ideal Module  app eq iff 35f46d49758c: P2 M Global Theory QCoh exists ideal Module  app eq iff 35f46d49758c
-- statement:
--   The P2 M Global Theory QCoh exists ideal Module  app eq iff 35f46d49758c construction uses the P2 M Global Theory QCoh exists ideal Module  app eq iff 35f46d49758c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L476-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L476-L479

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open QCoh Twist
variable {X : Scheme.{0}} {L M : LB X} {J : X.Modules}

theorem P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_35f46d49758c (I : X.IdealSheafData) (V : X.Opens) (f : Γ(X, V)) :
    (∃ t, structureModuleSectionsEquiv V ((idealModuleι I).app V t) = f) ↔
      I.subschemeι.app V f = 0 := by sorry

alias «GlobalTheory».«QCoh».«exists_idealModuleι_app_eq_iff» := P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_35f46d49758c
