-- Prove2me | Theorems.hex_24.hex_ec.Thm_GlobalTheory_ZarhinFam_prod_prod_zpow_mul
-- name    : GlobalTheory.ZarhinFam.prod_prod_zpow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:14.857901+00:00
-- url     : https://prove2.me/theorems/24ec6b45-5c73-5363-83e0-67a69e926613
-- title:
--   Zarhin Fam: prod prod zpow mul
-- statement:
--   The Zarhin Fam construction uses the prod prod zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinKernelLinearAlgebraTrivial.lean#L15-L22

import Mathlib
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.prod_prod_zpow_mul {G : Type} [CommGroup G] (P Q : Matrix (Fin 4) (Fin 4) ℤ) (w : Fin 4 → G)
    (a : Fin 4) : ∏ k, (∏ i, w i ^ Q k i) ^ P a k = ∏ i, w i ^ (P * Q) a i := by sorry
