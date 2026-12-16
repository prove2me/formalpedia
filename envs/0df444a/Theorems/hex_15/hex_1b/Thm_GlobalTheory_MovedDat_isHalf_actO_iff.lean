-- Prove2me | Theorems.hex_15.hex_1b.Thm_GlobalTheory_MovedDat_isHalf_actO_iff
-- name    : GlobalTheory.MovedDat.isHalf_actO_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:46:31.162192+00:00
-- url     : https://prove2.me/theorems/151bb3ed-bb7b-588a-ad5e-ec635689eb5c
-- title:
--   Moved Dat: is Half act O iff
-- statement:
--   The Moved Dat construction uses the is Half act O iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DescentDataStepExponents.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DescentDataStepExponents.lean#L40-L51

import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_8c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RdAt
import Definitions.hex_20.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralFiniteAdeleOfSplitPlaceComponentsStatement
import Definitions.hex_e7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionAtLevelPlaceStatement
import Definitions.hex_66.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLocalFactorEqIteratedChainDatumStatement
import Definitions.hex_cd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalGroupsMatrixReadingStatement
import Definitions.hex_19.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepExponents
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.MovedDat
open GlobalTheory.LocMod.StepVec

theorem GlobalTheory.MovedDat.isHalf_actO_iff {D : D7} (S T : HSp D) (g : GA D S) (h : GA D T) (e : AE D) (x : WO S T) :
    IsHalf e (actO S T g h x) ↔ IsHalf e x := by sorry
