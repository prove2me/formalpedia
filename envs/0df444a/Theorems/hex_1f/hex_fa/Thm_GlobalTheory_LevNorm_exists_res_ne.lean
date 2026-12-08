-- Prove2me | Theorems.hex_1f.hex_fa.Thm_GlobalTheory_LevNorm_exists_res_ne
-- name    : GlobalTheory.LevNorm.exists_res_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:27:24.3554+00:00
-- url     : https://prove2.me/theorems/1ffa4137-aaf4-5ee4-8ad7-edd70d3ef0d5
-- title:
--   Lev Norm: exists res ne
-- statement:
--   The Lev Norm construction uses the exists res ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SettingNormaliser.lean#L179-L184

import Mathlib
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupConjugateTransposeMatrixStatement
import Definitions.hex_af.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComplementFrameDiagModConductorStatement
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerSubConjNotMemSelfConjugatePlaceStatement
import Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugateStatement
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SettingNormaliser
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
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
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis Formalism.UG
open Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar kField

theorem GlobalTheory.LevNorm.exists_res_ne (I : AutInst) (Q : Pl I.E) (h : ∃ δ δ' : 𝓞 I.E, (δ' : I.E) = star (δ : I.E) ∧ δ - δ' ∉ Q.asIdeal) :
    ∃ δ : Formalism.L2.Herm.intAf I.F I.E, resS I.F Q (δ - sigInt I δ) ≠ 0 := by sorry
