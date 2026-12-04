-- Prove2me | Theorems.hex_11.hex_7a.Thm_GlobalTheory_CompanionTheory_WordCount_sub_last
-- name    : GlobalTheory.CompanionTheory.WordCount.sub_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:56:05.264912+00:00
-- url     : https://prove2.me/theorems/117ad11f-4f98-5f15-a204-7854c6b8d08b
-- title:
--   Word Count: sub last
-- statement:
--   The Word Count construction uses the sub last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L96-L103

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}

theorem GlobalTheory.CompanionTheory.WordCount.sub_last {ι : Type*} [DecidableEq ι] {n : ℕ} (w : Fin (n + 1) → α) (c : Fin (n + 1) → ι) (i : ι) :
    ((List.finRange (n + 1)).filter (fun p => c p = i)).map w =
      ((List.finRange n).filter (fun p => c p.castSucc = i)).map (fun p => w p.castSucc) ++
        (if c (Fin.last n) = i then [w (Fin.last n)] else []) := by sorry
