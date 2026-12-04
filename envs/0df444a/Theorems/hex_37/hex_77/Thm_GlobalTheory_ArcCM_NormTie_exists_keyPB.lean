-- Prove2me | Theorems.hex_37.hex_77.Thm_GlobalTheory_ArcCM_NormTie_exists_keyPB
-- name    : GlobalTheory.ArcCM.NormTie.exists_keyPB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:48:11.948418+00:00
-- url     : https://prove2.me/theorems/3777d2b6-45fa-5866-8b67-7c451356967a
-- title:
--   Norm Tie: exists key PB
-- statement:
--   The Norm Tie construction uses the exists key PB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmMetrisedLineLengthsEqSectionLieNorms.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmMetrisedLineLengthsEqSectionLieNorms.lean#L52-L65

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBOn
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamLenOfIsHerm
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_KeyPow_exists_keyPB
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_ThetaDegree_IsPullOf_exists_keyPB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries ComplexOrder
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.NormTie
variable {K : Type} [Field K] {D₀ : Out.DegPre K} {DC : Out.DegPre ℂ} {σ : K →+* ℂ} (p : Out.IsPullDeg σ D₀ DC)

theorem GlobalTheory.ArcCM.NormTie.exists_keyPB {th : D₀.P.L.Sec} {thC : DC.P.L.Sec} (h : ThBC p th thC) (hg : 1 ≤ D₀.P.g) (hn : ThNZ th)
    (v : Fin D₀.P.g → (epsR K ⟶ D₀.P.A)) (hv : IsLieBasis v) :
    ∃ hg' hn' v' hv', KeyPB ⟨DC.P, hg', DC.rig, DC.rig_gen, thC, hn', v', hv'⟩
      ⟨D₀.P, hg, D₀.rig, D₀.rig_gen, th, hn, v, hv⟩ σ := by sorry
