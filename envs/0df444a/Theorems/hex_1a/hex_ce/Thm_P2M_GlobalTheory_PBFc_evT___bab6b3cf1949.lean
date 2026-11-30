-- Prove2me | Theorems.hex_1a.hex_ce.Thm_P2M_GlobalTheory_PBFc_evT___bab6b3cf1949
-- name    : P2M_GlobalTheory_PBFc_evT___bab6b3cf1949
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:05:45.820585+00:00
-- url     : https://prove2.me/theorems/1ace195f-3943-556b-912c-7d8ec649bad4
-- title:
--   P2 M Global Theory PBFc ev T   bab6b3cf1949: P2 M Global Theory PBFc ev T   bab6b3cf1949
-- statement:
--   The P2 M Global Theory PBFc ev T   bab6b3cf1949 construction uses the P2 M Global Theory PBFc ev T   bab6b3cf1949 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L165-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L165-L182

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_PBFc_evT___bab6b3cf1949 {X : SimplicialObject Spc} {K : Cx R} {k k' : ℤ} (hk : k + 1 = k') (γ : Cochain (totChains R X) K k)
    (a b : ℕ) (s t : ℤ) (hs : -((a + b : ℕ) : ℤ) + k = s) (ht : -((a + b : ℕ) : ℤ) + k' = t) (U : Scheme.{0})
    (y : BSx X a b U) :
    evT (δ k k' γ) a b t ht U y = Sec.map (K.d s t) (evT γ a b s hs U y) +
      k'.negOnePow • (hB γ t a b U y + (a : ℤ).negOnePow • vB γ t a b U y) := by sorry

alias «GlobalTheory».«PBFc».«evT_δ» := P2M_GlobalTheory_PBFc_evT___bab6b3cf1949
