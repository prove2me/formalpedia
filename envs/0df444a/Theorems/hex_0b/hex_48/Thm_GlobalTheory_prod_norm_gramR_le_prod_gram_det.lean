-- Prove2me | Theorems.hex_0b.hex_48.Thm_GlobalTheory_prod_norm_gramR_le_prod_gram_det
-- name    : GlobalTheory.prod_norm_gramR_le_prod_gram_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:37:30.404666+00:00
-- url     : https://prove2.me/theorems/0b489cfe-679a-56a8-aee4-cf9d7bf449fe
-- title:
--   Global Theory: prod norm gram R le prod gram det
-- statement:
--   The Global Theory construction uses the prod norm gram R le prod gram det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L92-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L92-L111

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
open GramPlacesCS

theorem GlobalTheory.prod_norm_gramR_le_prod_gram_det :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (K0 : Subfield K), IsCMSub K0 →
    ∀ (n j : ℕ) (G : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ),
    IsRatHerm K0 G X → ∀ e : Fin j → Fin n → K,
      ∏ v : InfinitePlace K, ‖v.embedding (gramR G e)‖ ≤
        ∏ v : InfinitePlace K, (gram X v e).det.re := by sorry
