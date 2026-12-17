-- Prove2me | Theorems.hex_3f.hex_a6.Thm_GlobalTheory_BadPt_Descent_exists_mul_mem
-- name    : GlobalTheory.BadPt.Descent.exists_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:31.771456+00:00
-- url     : https://prove2.me/theorems/3fa642ca-5f95-56e1-9662-fad10a6780f9
-- title:
--   Descent: exists mul mem
-- statement:
--   The Descent construction uses the exists mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L150-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L150-L160

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_5f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionCompleteToDvr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_d8.hex_03.Thm_GlobalTheory_TwoLattices_exists_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullback_map_app_pullbackSections pullbackSections_smul)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.Descent
open IsLocalRing
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem GlobalTheory.BadPt.Descent.exists_mul_mem (y : FractionRing (Cpl R)) : ∃ r : R, r ≠ 0 ∧
    toCpl R K (algebraMap R K r) * y ∈ (algebraMap (Cpl R) (FractionRing (Cpl R))).range := by sorry
