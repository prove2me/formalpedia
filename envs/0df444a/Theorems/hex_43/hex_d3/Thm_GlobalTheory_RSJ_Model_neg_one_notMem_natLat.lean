-- Prove2me | Theorems.hex_43.hex_d3.Thm_GlobalTheory_RSJ_Model_neg_one_notMem_natLat
-- name    : GlobalTheory.RSJ.Model.neg_one_notMem_natLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:23:59.379974+00:00
-- url     : https://prove2.me/theorems/43d30f04-673e-58ad-bd3c-3d4eed7c05e1
-- title:
--   Model: neg one not Mem nat Lat
-- statement:
--   The Model construction uses the neg one not Mem nat Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L132-L144

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSJ.Model.neg_one_notMem_natLat (N : ℕ) (v : HeightOneSpectrum (𝓞 E)) (hv : (N : 𝓞 E) ∈ v.asIdeal) :
    (-1 : Af E) ∉ natLat E N := by sorry
