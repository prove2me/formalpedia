-- Prove2me | Theorems.hex_18.hex_33.Thm_GlobalTheory_LatSplitPrime_exists_nat_mul
-- name    : GlobalTheory.LatSplitPrime.exists_nat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:17:16.143219+00:00
-- url     : https://prove2.me/theorems/1833e924-5c98-46b8-875c-879f7813d247
-- title:
--   Lat Split Prime: exists nat mul
-- statement:
--   The Lat Split Prime construction uses the exists nat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L303-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L303-L320

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatSplitPrime.exists_nat_mul {q : ℕ} (hq : q.Prime) {k : ℕ} (c : Fin k → 𝓞 E) (h0 : ∀ i, c i ≠ 0)
    (hc : ∀ i, IsCoprime (c i) (q : 𝓞 E)) : ∃ (N : ℕ) (m : Fin k → 𝓞 E), ¬ q ∣ N ∧ ∀ i, m i * c i = N := by sorry
