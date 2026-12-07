-- Prove2me | Theorems.hex_40.hex_1d.Thm_GlobalTheory_DblUnfoldCont_transpose_blkMat
-- name    : GlobalTheory.DblUnfoldCont.transpose_blkMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:21:21.250577+00:00
-- url     : https://prove2.me/theorems/401d0477-a4a1-5310-a431-4d933ac12f93
-- title:
--   Dbl Unfold Cont: transpose blk Mat
-- statement:
--   The Dbl Unfold Cont construction uses the transpose blk Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactOfIsStabSkew.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactOfIsStabSkew.lean#L31-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_21.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabDefinite
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblUnfoldCont
open Matrix

theorem GlobalTheory.DblUnfoldCont.transpose_blkMat {n : ℕ} (x y : Matrix (Fin n) (Fin n) ℂ) :
    (blkMat finSumFinEquiv x y)ᵀ = blkMat finSumFinEquiv xᵀ yᵀ := by sorry
