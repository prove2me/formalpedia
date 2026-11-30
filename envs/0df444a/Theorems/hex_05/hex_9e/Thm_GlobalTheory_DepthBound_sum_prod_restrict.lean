-- Prove2me | Theorems.hex_05.hex_9e.Thm_GlobalTheory_DepthBound_sum_prod_restrict
-- name    : GlobalTheory.DepthBound.sum_prod_restrict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:29:31.500089+00:00
-- url     : https://prove2.me/theorems/059e619e-be95-5780-abb3-8c92634383c9
-- title:
--   Depth Bound: sum prod restrict
-- statement:
--   The Depth Bound construction uses the sum prod restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L59-L71

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound

theorem GlobalTheory.DepthBound.sum_prod_restrict {k ι : Type} [CommRing k] [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (P : MvPolynomial (ι × Fin n) k) (hP : ∀ mo ∈ P.support, ∀ l b, mo (l, b) ≠ 0 → b ∈ S)
    (mu mu' : Fin n → (ι →₀ ℕ) → k) (h1 : ∀ mo ∈ P.support, ∀ b ∈ S, mu b (colM mo b) = mu' b (colM mo b))
    (h0 : ∀ b, b ∉ S → mu' b 0 = 1) :
    ∑ mo ∈ P.support, P.coeff mo * ∏ b ∈ S, mu b (colM mo b) =
      ∑ mo ∈ P.support, P.coeff mo * ∏ b, mu' b (colM mo b) := by sorry
