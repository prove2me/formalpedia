-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.pTop_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:36.796129+00:00
-- url     : https://prove2.me/submissions/78694241-cf3d-4739-81f1-eaa1893df71e

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_Amp_StabHaar_pTop_eq
import Theorems.hex_15.hex_e1.Thm_P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31
import Theorems.hex_b1.hex_77.Thm_GlobalTheory_Amp_StabHaar_hm_swap
import Theorems.hex_ca.hex_e7.Thm_GlobalTheory_Amp_StabHaar_pTop_shear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (q₀ : PTop k r j) : ∃ T : PTop k r j → PTop k r j, MeasurePreserving T volume volume ∧
    ∀ q, pTop k r j q * pTop k r j q₀ = pTop k r j (T q) := by
  obtain ⟨T, hT, h⟩ := pTop_shear (-1) q₀
  exact ⟨T, hT, fun q => by
    rw [pTop_eq, pTop_eq, pTop_eq, h, pEl_mul', hm_swap, add_comm (topL k r j q).1, add_comm (topL k r j q).2]⟩
end GlobalTheory.Amp.StabHaar
