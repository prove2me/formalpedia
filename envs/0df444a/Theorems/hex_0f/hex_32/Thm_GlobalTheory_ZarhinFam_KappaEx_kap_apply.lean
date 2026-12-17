-- Prove2me | Theorems.hex_0f.hex_32.Thm_GlobalTheory_ZarhinFam_KappaEx_kap_apply
-- name    : GlobalTheory.ZarhinFam.KappaEx.kap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:03:26.184562+00:00
-- url     : https://prove2.me/theorems/0f32d041-2610-5f08-a0b3-2fc7b5b7bcf9
-- title:
--   Kappa Ex: kap apply
-- statement:
--   The Kappa Ex construction uses the kap apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinSymplecticTransfer.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinSymplecticTransfer.lean#L56-L60

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_c6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinSymplecticTransfer
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_e3.Thm_GlobalTheory_PeriodOnto_kap_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.KappaEx

theorem GlobalTheory.ZarhinFam.KappaEx.kap_apply (h d : ℕ) (k : Fin 8) (a : Fin (8 * h) ⊕ Fin (8 * h) → ℤ) :
    kap h d k a = ∑ l, vMat d (sig k) (sig l) • blk h l a := by sorry
