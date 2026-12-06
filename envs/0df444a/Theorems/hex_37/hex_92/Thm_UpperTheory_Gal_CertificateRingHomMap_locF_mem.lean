-- Prove2me | Theorems.hex_37.hex_92.Thm_UpperTheory_Gal_CertificateRingHomMap_locF_mem
-- name    : UpperTheory.Gal.CertificateRingHomMap.locF_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:59.174149+00:00
-- url     : https://prove2.me/theorems/3792dc02-6e34-5028-a869-4ef7c719d048
-- title:
--   Certificate Ring Hom Map: loc F mem
-- statement:
--   The Certificate Ring Hom Map construction uses the loc F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CompLocOfApart.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CompLocOfApart.lean#L97-L98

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

theorem UpperTheory.Gal.CertificateRingHomMap.locF_mem {w : Plc E} (hw : IsSplitAt w) (x : GL (Fin n) (w.adicCompletion E)) : (locF hw x).1 ∈ locU n w := by sorry
