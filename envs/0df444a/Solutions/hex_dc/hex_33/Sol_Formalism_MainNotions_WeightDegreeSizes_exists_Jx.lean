-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.exists_Jx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:43:38.665774+00:00
-- url     : https://prove2.me/submissions/5102f196-afd2-4640-9e9c-f90b4228fc8d

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_4a.hex_3f.Thm_Formalism_MainNotions_WeightDegreeSizes_fibreLe
import Theorems.hex_22.hex_59.Thm_Formalism_MainNotions_WeightDegreeSizes_exponentCond_of_sum
import Theorems.hex_bc.hex_87.Thm_Formalism_MainNotions_WeightDegreeSizes_exists_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {L : SizeData₂ D} {Z : JumpSetsAlt.Prov D} {Y : LocF D} {A0 CJ A : ℝ}
    (h : JumpSetsAlt.PointsLemma D L Z A0 CJ A) (hS : LiftParameterConditions D L Y A0) :
    ∃ (X : LocalQuadraticParts.Loc D) (J : ℕ → ℕ → ℕ), JTie D X J ∧ admJ D L X CJ A ∧
      ∀ j ∈ SizeData₂.lifts D, InclOk L Z Y j (J j) ∧ IndexOk L Z Y j (J j) := by
  obtain ⟨J, hJ, hI⟩ := exists_J h hS
  exact ⟨⟨fun j w => (J j (D.what₂.places.resChar w) : ℝ)⟩, J, fun _ _ => rfl, exponentCond_of_sum (fibreLe D) (fun _ _ => rfl) hJ, hI⟩
end Formalism.MainNotions.WeightDegreeSizes
