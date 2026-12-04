-- Prove2me | Theorems.hex_1f.hex_dd.Thm_P2M_GlobalTheory_ThetaClosure_eval__smul_42e3a23f4467
-- name    : P2M_GlobalTheory_ThetaClosure_eval__smul_42e3a23f4467
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:52.689851+00:00
-- url     : https://prove2.me/theorems/1fdddb00-ec39-529f-a0b1-5d5035be89a9
-- title:
--   P2 M Global Theory Theta Closure eval  smul 42e3a23f4467: P2 M Global Theory Theta Closure eval  smul 42e3a23f4467
-- statement:
--   The P2 M Global Theory Theta Closure eval  smul 42e3a23f4467 construction uses the P2 M Global Theory Theta Closure eval  smul 42e3a23f4467 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTraitSpecialisationOfMemClosureThetaPoints.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTraitSpecialisationOfMemClosureThetaPoints.lean#L24-L33

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCharts
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_35.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDiscreteValuationRingOfMemClosureCBis
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfIsIntegralImageStatement
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ConeClosureArcOfIntegralImageReductionStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTraitSpecialisationOfMemClosureThetaPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaClosure
open GlobalTheory.ThetaCharts GlobalTheory.LevCover

theorem P2M_GlobalTheory_ThetaClosure_eval__smul_42e3a23f4467 {R K J : Type} [CommRing R] [CommRing K] (f : R →+* K) {G : MvPolynomial J R} {d : ℕ}
    (hG : G.IsHomogeneous d) (c : K) (v : J → K) :
    MvPolynomial.eval₂ f (c • v) G = c ^ d * MvPolynomial.eval₂ f v G := by sorry

alias «GlobalTheory».«ThetaClosure».«eval₂_smul» := P2M_GlobalTheory_ThetaClosure_eval__smul_42e3a23f4467
