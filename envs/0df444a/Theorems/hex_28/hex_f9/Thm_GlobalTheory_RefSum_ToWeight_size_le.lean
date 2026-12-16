-- Prove2me | Theorems.hex_28.hex_f9.Thm_GlobalTheory_RefSum_ToWeight_size_le
-- name    : GlobalTheory.RefSum.ToWeight.size_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:41:32.729601+00:00
-- url     : https://prove2.me/theorems/28f909c9-ce9b-5141-8f10-0f2beaf98381
-- title:
--   To Weight: size le
-- statement:
--   The To Weight construction uses the size le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReferenceWeightOfTheta.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReferenceWeightOfTheta.lean#L72-L85

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_ca.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfMemBadPrimes
import Definitions.hex_ef.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthUnitSizeBoundsStatement
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceExponentPrimeBoundStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBoundsStatement
import Definitions.hex_82.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfTheta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7a.hex_2a.Thm_Formalism_L2_Indef_Tree_size_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.ToWeight

theorem GlobalTheory.RefSum.ToWeight.size_le {f r l n m d σ c : ℝ} (hf : 1 ≤ f) (hr : 1 ≤ r) (hl : 1 ≤ l) (hm0 : 0 ≤ m) (hm : 2 * m ≤ n)
    (hn : n ≤ 20 * f * r ^ 2) (hd : d ≤ 3 * l) (hc : 0 ≤ c) (hσ : σ ≤ c * (f * r * l)) :
    m * (f * r) * d + σ ≤ (30 + c) * (f * r * l) ^ 12 := by sorry
