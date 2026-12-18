-- Prove2me | Theorems.hex_0e.hex_83.Thm_P2M_GlobalTheory_ParaForce_transvection_apply__5a424e425ab8
-- name    : P2M_GlobalTheory_ParaForce_transvection_apply__5a424e425ab8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:26:26.459601+00:00
-- url     : https://prove2.me/theorems/0e83a52e-0a14-5cde-879d-145a18972ccd
-- title:
--   P2 M Global Theory Para Force transvection apply  5a424e425ab8: P2 M Global Theory Para Force transvection apply  5a424e425ab8
-- statement:
--   The P2 M Global Theory Para Force transvection apply  5a424e425ab8 construction uses the P2 M Global Theory Para Force transvection apply  5a424e425ab8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOneAddVecMulVecSingle.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOneAddVecMulVecSingle.lean#L121-L128

import Mathlib
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_ea.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedSubgroupColumnMatricesEntryZeroStatement
import Definitions.hex_a8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivOutsideLoc
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_67.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOneAddVecMulVecSingle
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.CenFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ParaForce

theorem P2M_GlobalTheory_ParaForce_transvection_apply__5a424e425ab8 {R : Type} [CommRing R] {n : ℕ} (i j a c : Fin n) (x : R) :
    Matrix.transvection i j x a c = (1 : Matrix (Fin n) (Fin n) R) a c + if a = i ∧ c = j then x else 0 := by sorry

alias «GlobalTheory».«ParaForce».«transvection_apply'» := P2M_GlobalTheory_ParaForce_transvection_apply__5a424e425ab8
