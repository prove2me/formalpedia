-- Prove2me | Theorems.hex_48.hex_51.Thm_GlobalTheory_ZarhinFam_SpanFam_sum_fam_mul_bar
-- name    : GlobalTheory.ZarhinFam.SpanFam.sum_fam_mul_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:14:08.985153+00:00
-- url     : https://prove2.me/theorems/48518979-6439-5ec0-9c8b-ae04b2b3fb04
-- title:
--   Span Fam: sum fam mul bar
-- statement:
--   The Span Fam construction uses the sum fam mul bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinOrderSpanningFamilyPosDefMatrix.lean#L132-L141

import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_d9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinOrderSpanningFamilyPosDefMatrix
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.SpanFam

theorem GlobalTheory.ZarhinFam.SpanFam.sum_fam_mul_bar {d : ℕ} (hd : 0 < d) :
    ∑ t, fam d t * bar d (fam d t) = ((8 * d : ℕ) : ord d) := by sorry
