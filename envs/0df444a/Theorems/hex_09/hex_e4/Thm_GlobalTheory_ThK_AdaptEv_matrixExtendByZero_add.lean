-- Prove2me | Theorems.hex_09.hex_e4.Thm_GlobalTheory_ThK_AdaptEv_matrixExtendByZero_add
-- name    : GlobalTheory.ThK.AdaptEv.matrixExtendByZero_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:55:14.315457+00:00
-- url     : https://prove2.me/theorems/09e4f028-bea6-5bfe-8253-b46b1bdbd8f7
-- title:
--   Adapt Ev: matrix Extend By Zero add
-- statement:
--   The Adapt Ev construction uses the matrix Extend By Zero add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L38-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_0a.hex_cc.Thm_Formalism_L2_Pj_matrixExtendByZero_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.matrixExtendByZero_add {κ ι κ₁ R : Type} [AddZeroClass R] (eq : κ ≃ ι ⊕ κ₁) (a b : κ₁ → R) :
    ext0 eq (a + b) = ext0 eq a + ext0 eq b := by sorry
