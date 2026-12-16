-- Prove2me | Theorems.hex_11.hex_28.Thm_GlobalTheory_ShareRanks_indep_mul
-- name    : GlobalTheory.ShareRanks.indep_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:32:18.08273+00:00
-- url     : https://prove2.me/theorems/11285131-4aac-51aa-9401-5ace3498ec91
-- title:
--   Share Ranks: indep mul
-- statement:
--   The Share Ranks construction uses the indep mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L132-L146

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyRealDegreeAndChartDimensionEq
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponentStatement
import Definitions.hex_59.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeightStatement
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLeStatement
import Definitions.hex_7a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoBinomialRatioBoundsStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeights
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareRanks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareRanks.indep_mul (X : Data E r) {la : Wt X.Ψ r} {w : Frame X.Ψ r → ℂ} (hw : DifferentiableOn ℂ w X.dom)
    (hw0 : ∃ x ∈ X.dom, w x ≠ 0) {m : ℕ} {f : Fin m → Frame X.Ψ r → ℂ} (hf : ∀ q, X.IsBddSec la (f q))
    (hi : ∀ u : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, u q * f q x = 0) → u = 0) :
    ∀ u : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, u q * (f q * w) x = 0) → u = 0 := by sorry
