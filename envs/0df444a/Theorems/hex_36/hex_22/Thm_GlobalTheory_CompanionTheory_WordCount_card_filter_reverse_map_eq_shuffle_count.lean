-- Prove2me | Theorems.hex_36.hex_22.Thm_GlobalTheory_CompanionTheory_WordCount_card_filter_reverse_map_eq_shuffle_count
-- name    : GlobalTheory.CompanionTheory.WordCount.card_filter_reverse_map_eq_shuffle_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:54:03.488007+00:00
-- url     : https://prove2.me/theorems/36223a45-c3ad-5adc-acd1-904b1a368056
-- title:
--   Word Count: card filter reverse map eq shuffle count
-- statement:
--   The Word Count construction uses the card filter reverse map eq shuffle count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L131-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L131-L178

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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

theorem GlobalTheory.CompanionTheory.WordCount.card_filter_reverse_map_eq_shuffle_count {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → α) (E : ι → List α) :
    (Finset.univ.filter fun c : Fin n → ι =>
      ∀ i, (((List.finRange n).filter (fun p => c p = i)).map w).reverse = E i).card = T (List.ofFn w).reverse E := by sorry
