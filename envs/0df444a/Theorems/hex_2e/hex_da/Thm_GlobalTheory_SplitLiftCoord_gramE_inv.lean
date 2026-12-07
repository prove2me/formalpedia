-- Prove2me | Theorems.hex_2e.hex_da.Thm_GlobalTheory_SplitLiftCoord_gramE_inv
-- name    : GlobalTheory.SplitLiftCoord.gramE_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:31.484652+00:00
-- url     : https://prove2.me/theorems/2eda3331-7f19-5f6a-8c97-4512ef2d6323
-- title:
--   Split Lift Coord: gram E inv
-- statement:
--   The Split Lift Coord construction uses the gram E inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L24-L29

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.SplitLiftCoord
open Matrix
variable {K : Type} [CommRing K] {M : Type} [Fintype M] [DecidableEq M]

theorem GlobalTheory.SplitLiftCoord.gramE_inv {J₁ J₁' : Matrix M M K} (h : J₁' * J₁ = 1) {η η' : K} (hη : η' * η = 1) :
    fromBlocks 0 (fromCols 0 (of fun _ _ => η')) (fromRows 0 1) (fromBlocks J₁' 0 0 0) * gramE J₁ η = 1 := by sorry
