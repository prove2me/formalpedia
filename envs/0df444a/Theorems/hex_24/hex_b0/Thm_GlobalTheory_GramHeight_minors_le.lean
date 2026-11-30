-- Prove2me | Theorems.hex_24.hex_b0.Thm_GlobalTheory_GramHeight_minors_le
-- name    : GlobalTheory.GramHeight.minors_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:14:55.426939+00:00
-- url     : https://prove2.me/theorems/24b03648-7f37-555a-910b-6a9f3d75683d
-- title:
--   Gram Height: minors le
-- statement:
--   The Gram Height construction uses the minors le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L321-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivIntegral.lean#L321-L396

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)

theorem GlobalTheory.GramHeight.minors_le (Z Z₂ : GramM D) (h : ∀ a b, IsIntegral ℤ (Z a b)) (he : ZEquiv Z Z₂) {c Y : ℝ} (hc : 1 ≤ c)
    (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ Y) {j : ℕ} (I J : Fin j ↪o Fin (D.R.rS + 1))
    (hb : ∀ τ, ‖embS D τ (Z₂.submatrix I J).det‖ ≤ c * ∏ l ∈ Finset.Icc 1 (D.R.rS + 1),
      (max 1 ‖embS D τ (leadMinorE Z l)‖ * max 1 ‖embS D τ (leadMinorE Z l)‖⁻¹)) :
    ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ) ≤ (Y * c) ^ D.R.f * QQ D Z ^ 2 ∧
    ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z₂ I J τ)⁻¹ ≤ (Y * c) ^ D.R.f * QQ D Z ^ 2 := by sorry
