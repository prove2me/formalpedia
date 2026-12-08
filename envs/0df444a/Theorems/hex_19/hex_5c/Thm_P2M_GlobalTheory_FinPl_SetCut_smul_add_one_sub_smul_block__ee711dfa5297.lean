-- Prove2me | Theorems.hex_19.hex_5c.Thm_P2M_GlobalTheory_FinPl_SetCut_smul_add_one_sub_smul_block__ee711dfa5297
-- name    : P2M_GlobalTheory_FinPl_SetCut_smul_add_one_sub_smul_block__ee711dfa5297
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:01:55.897753+00:00
-- url     : https://prove2.me/theorems/195cfa78-2829-5b51-8740-277ea59ed853
-- title:
--   P2 M Global Theory Fin Pl Set Cut smul add one sub smul block  ee711dfa5297: P2 M Global Theory Fin Pl Set Cut smul add one sub smul block  ee711dfa5297
-- statement:
--   The P2 M Global Theory Fin Pl Set Cut smul add one sub smul block  ee711dfa5297 construction uses the P2 M Global Theory Fin Pl Set Cut smul add one sub smul block  ee711dfa5297 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryIdempotentCutMemFourierJacobiBesselGroup.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryIdempotentCutMemFourierJacobiBesselGroup.lean#L30-L37

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_3d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryIdempotentCutMemFourierJacobiBesselGroup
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SetCut

theorem P2M_GlobalTheory_FinPl_SetCut_smul_add_one_sub_smul_block__ee711dfa5297 {R : Type} [CommRing R] {n m k : ℕ} (c : R)
    (j : Matrix (Fin n) (Fin m) R) (p : Matrix (Fin m) (Fin n) R) (M : Matrix (Fin m) (Fin m) R)
    (j' : Matrix (Fin n) (Fin k) R) (p' : Matrix (Fin k) (Fin n) R)
    (h : j * p + j' * p' = 1) :
    c • (j * M * p + j' * (1 : Matrix (Fin k) (Fin k) R) * p') + (1 - c) • (1 : Matrix (Fin n) (Fin n) R) =
      j * (c • M + (1 - c) • (1 : Matrix (Fin m) (Fin m) R)) * p + j' * (1 : Matrix (Fin k) (Fin k) R) * p' := by sorry

alias «GlobalTheory».«FinPl».«SetCut».«smul_add_one_sub_smul_block₂» := P2M_GlobalTheory_FinPl_SetCut_smul_add_one_sub_smul_block__ee711dfa5297
