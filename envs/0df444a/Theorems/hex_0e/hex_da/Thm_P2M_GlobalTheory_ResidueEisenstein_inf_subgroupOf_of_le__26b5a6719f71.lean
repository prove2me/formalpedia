-- Prove2me | Theorems.hex_0e.hex_da.Thm_P2M_GlobalTheory_ResidueEisenstein_inf_subgroupOf_of_le__26b5a6719f71
-- name    : P2M_GlobalTheory_ResidueEisenstein_inf_subgroupOf_of_le__26b5a6719f71
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:33:12.588745+00:00
-- url     : https://prove2.me/theorems/0edaa1d7-947e-5629-b8a7-cb8c859ebb36
-- title:
--   P2 M Global Theory Residue Eisenstein inf subgroup Of of le  26b5a6719f71: P2 M Global Theory Residue Eisenstein inf subgroup Of of le  26b5a6719f71
-- statement:
--   The P2 M Global Theory Residue Eisenstein inf subgroup Of of le  26b5a6719f71 construction uses the P2 M Global Theory Residue Eisenstein inf subgroup Of of le  26b5a6719f71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalIsotropicStabiliserSplitLattice.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalIsotropicStabiliserSplitLattice.lean#L14-L18

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_b6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameUnipotentRadicalClosedFundDomainMassOneStatement
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionWittFrameStabilizerStatement
import Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalPropertiesStatement
import Definitions.hex_cc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeNormOneLeviWittFrameStabilizerStatement
import Definitions.hex_48.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ResidueEisenstein

theorem P2M_GlobalTheory_ResidueEisenstein_inf_subgroupOf_of_le__26b5a6719f71 {G : Type} [Group G] {Γ P H : Subgroup G} (h : H ≤ P) :
    (Γ ⊓ P).subgroupOf H = Γ.subgroupOf H := by sorry

alias «GlobalTheory».«ResidueEisenstein».«inf_subgroupOf_of_le'» := P2M_GlobalTheory_ResidueEisenstein_inf_subgroupOf_of_le__26b5a6719f71
