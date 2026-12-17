-- Prove2me | Theorems.hex_14.hex_21.Thm_GlobalTheory_GrassTopProd_wt_add
-- name    : GlobalTheory.GrassTopProd.wt_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:36:57.830718+00:00
-- url     : https://prove2.me/theorems/14214715-2cbb-5b8c-bda8-0957033e4f3f
-- title:
--   Grass Top Prod: wt add
-- statement:
--   The Grass Top Prod construction uses the wt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopies.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormProdGrassmannianBasisCopies.lean#L10-L13

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopies
import Theorems.hex_17.hex_73.Thm_GlobalTheory_WeightGen_wt_add
import Theorems.hex_8d.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_T0_WH_wt_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTopProd

theorem GlobalTheory.GrassTopProd.wt_add {ι : Type} (a b : ι × ℕ →₀ ℕ) :
    GlobalTheory.GrassTop.wt (a + b) = GlobalTheory.GrassTop.wt a + GlobalTheory.GrassTop.wt b := by sorry
