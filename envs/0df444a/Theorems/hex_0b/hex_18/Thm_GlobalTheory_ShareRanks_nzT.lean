-- Prove2me | Theorems.hex_0b.hex_18.Thm_GlobalTheory_ShareRanks_nzT
-- name    : GlobalTheory.ShareRanks.nzT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:32:18.017556+00:00
-- url     : https://prove2.me/theorems/0b18346a-5819-5dac-95f7-c3848d16dfb6
-- title:
--   Share Ranks: nz T
-- statement:
--   The Share Ranks construction uses the nz T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L235-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelFlagDomainCuspFormRanksShiftedWeights.lean#L235-L243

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
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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

theorem GlobalTheory.ShareRanks.nzT (X : Data E r) {Ψ : Finset (E →+* ℂ)} (hΨ : X.Ψ = Ψ) (G : Matrix (Fin r) (Fin r) E) (p0 : ℕ)
    (hG : X.Gm = G) (hp : X.p0 = p0) (F : Frame Ψ r → ℂ) {la : Wt X.Ψ r}
    (hF : X.IsSec la (fun y => F (castFrame hΨ y))) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (hχ : X.χ la γ = 1)
    (x : Frame Ψ r) (hx : x ∈ GG Ψ G p0) (h : F (lact γ x) ≠ 0) : ∃ y ∈ X.dom, F (castFrame hΨ y) ≠ 0 := by sorry
