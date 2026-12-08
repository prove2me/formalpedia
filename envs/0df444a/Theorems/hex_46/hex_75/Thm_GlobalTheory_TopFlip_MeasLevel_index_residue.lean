-- Prove2me | Theorems.hex_46.hex_75.Thm_GlobalTheory_TopFlip_MeasLevel_index_residue
-- name    : GlobalTheory.TopFlip.MeasLevel.index_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:19:47.075662+00:00
-- url     : https://prove2.me/theorems/4675e09f-6fcf-5d32-b4f2-a948f4779c54
-- title:
--   Meas Level: index residue
-- statement:
--   The Meas Level construction uses the index residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlResidueSurjective.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlResidueSurjective.lean#L88-L99

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealQuotientVolumeGrowthOfScalarHypotheses
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricDoubleIntegralsPositionOneEqCellSum
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceOffTypePrimeDescription
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlResidueSurjective
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
open ValuativeRel
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.MeasLevel
variable {D : D7}

theorem GlobalTheory.TopFlip.MeasLevel.index_residue (w : Pl D.host.E) {n n' r s : ℕ} (h : n = r + s) (h' : n' = r + s) :
    ((blockTri (blk2 r) : Subgroup (GL (Fin n) 𝓀[Kw w])).index : ℝ) =
      (blockTri (blk2 r) : Subgroup (GL (Fin n') (kP w))).index := by sorry
