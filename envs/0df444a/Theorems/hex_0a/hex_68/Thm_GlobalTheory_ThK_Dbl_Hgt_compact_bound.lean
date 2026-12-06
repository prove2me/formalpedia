-- Prove2me | Theorems.hex_0a.hex_68.Thm_GlobalTheory_ThK_Dbl_Hgt_compact_bound
-- name    : GlobalTheory.ThK.Dbl.Hgt.compact_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:29.789499+00:00
-- url     : https://prove2.me/theorems/0a6876fd-99e5-5339-b40c-ae96d20be300
-- title:
--   Hgt: compact bound
-- statement:
--   The Hgt construction uses the compact bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L32-L55

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.Dbl.Hgt.compact_bound {Ω : Set (AF F)} (hΩ : IsCompact Ω) : ∃ (c : ℕ) (R : ℝ≥0), 0 < c ∧
    ∀ a ∈ Ω, (∀ w, ‖evInf F w a‖₊ ≤ R) ∧ ∀ v, ‖(c : Fv F v) * evFin F v a‖ ≤ 1 := by sorry
