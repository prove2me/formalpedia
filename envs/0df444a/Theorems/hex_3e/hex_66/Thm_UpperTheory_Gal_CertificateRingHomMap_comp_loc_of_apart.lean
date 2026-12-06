-- Prove2me | Theorems.hex_3e.hex_66.Thm_UpperTheory_Gal_CertificateRingHomMap_comp_loc_of_apart
-- name    : UpperTheory.Gal.CertificateRingHomMap.comp_loc_of_apart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:22.602566+00:00
-- url     : https://prove2.me/theorems/3e666c62-ab19-543b-8910-0195997bb5c6
-- title:
--   Certificate Ring Hom Map: comp loc of apart
-- statement:
--   The Certificate Ring Hom Map construction uses the comp loc of apart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CompLocOfApart.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CompLocOfApart.lean#L110-L112

import Mathlib
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_55.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LatticeDataThicknessBound
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_9f.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CompLocOfApart
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_fb.hex_8b.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU
open GlobalTheory.SplitPts (conjE)
open GroundTheory.Global.AdeleBaseChange (finiteAdeleMap finiteAdeleMap_algebraMap)
open GlobalTheory.LFun (KGL)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}

theorem UpperTheory.Gal.CertificateRingHomMap.comp_loc_of_apart {w u : Plc E} (hw : IsSplitAt w) (hu : GlobalTheory.Cong.Apart u w) (x : GL (Fin n) (w.adicCompletion E)) :
    comp u (loc hw x) = 1 := by sorry
