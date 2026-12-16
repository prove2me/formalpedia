-- Prove2me | Theorems.hex_40.hex_11.Thm_GlobalTheory_LocM_FJ_flagAt_bc
-- name    : GlobalTheory.LocM.FJ.flagAt_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:34:24.76087+00:00
-- url     : https://prove2.me/theorems/4011ba19-7341-5116-b6dc-7b1c2ed69210
-- title:
--   FJ: flag At bc
-- statement:
--   The FJ construction uses the flag At bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowLSOfNotDvd.lean#L184-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowLSOfNotDvd.lean#L184-L195

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_92.hex_7b.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPolPremises
import Definitions.hex_f8.hex_f2.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_MapPowLeOfIsPullUnif
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_bc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormsArcCompareStatement
import Definitions.hex_f1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowLSOfNotDvd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.LocM.FJ.flagAt_bc {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
    {i₀ : Idx H p} (Z : Mdl Y i₀) {k k' : Type} [Field k] [Field k'] (s : k →+* k') {x : Sp k ⟶ Z.X}
    {v : Vecs Dw (Y Z.i).t k} (h : Z.FlagAt x v) : Z.FlagAt (spMap s ≫ x) (v.bc s) := by sorry
