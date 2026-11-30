-- Prove2me | solution 1 for GlobalTheory.PointFlag.flag_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:56.858079+00:00
-- url     : https://prove2.me/submissions/305cc7b2-311e-4d36-880d-0b68eac255ef

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_PointFlag_isSat_of_le
import Theorems.hex_94.hex_10.Thm_GlobalTheory_PointFlag_sizeQ_le
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_PointFlag_isJump_of_large
import Theorems.hex_8c.hex_38.Thm_GlobalTheory_PointFlag_flag_sat
import Theorems.hex_35.hex_04.Thm_GlobalTheory_CountSteps_isSat_of_le
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
variable {I x} {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {τ : Fin a → ℝ}
namespace GlobalTheory.PointFlag
theorem _root_.solution (h : HasFlag I x S τ) (i : Fin a) : IsJump I x (τ i) := by
  have hlt : S i.castSucc < S i.succ := h.2.1 Fin.castSucc_lt_succ
  obtain ⟨h1, -, h3, h4⟩ := h.2.2.2.2.1 i
  have hle := sizeQ_le I x (flag_sat h i.succ).1
    (isSat_of_le _ _ (flag_sat h i.castSucc) hlt.le (flag_sat h i.succ).1) hlt.ne
  rw [h4, h3] at hle
  have h0 : stepLe I x (τ i) ≠ ⊥ := h3 ▸ ne_bot_of_gt hlt
  exact isJump_of_large I x h0 (le_antisymm ((GlobalTheory.T.canonicalLatticeFiltration_size_properties I x _ h1).2.2.2.2.1 h0) hle)
end GlobalTheory.PointFlag
