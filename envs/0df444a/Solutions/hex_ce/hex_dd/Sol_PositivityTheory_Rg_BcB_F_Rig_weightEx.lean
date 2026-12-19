-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.weightEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T02:28:30.214486+00:00
-- url     : https://prove2.me/submissions/46a4401c-f84d-4d6e-92d9-4beb36e44774

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_fb.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_AscSeedHolds2
import Definitions.hex_f6.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LWeightEx
import Theorems.hex_87.hex_8b.Thm_PositivityTheory_Rg_BcB_F_Rig_weight_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_86.hex_44.Thm_GlobalTheory_T_exists_algebraicWeight_of_automorphic_definiteUnitary
import Theorems.hex_6b.hex_22.Thm_GlobalTheory_ZH_WtLin_weight_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution : WeightEx := by
  intro E _ _ _ n π hπ τ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact weight_zero π hπ τ
  · exact GlobalTheory.T.exists_algebraicWeight_of_automorphic_definiteUnitary E n hn π hπ τ
end PositivityTheory.Rg.BcB.F.Rig
