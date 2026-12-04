-- Prove2me | solution 1 for PIW.NormChiNBi.chiNBi_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:39.132808+00:00
-- url     : https://prove2.me/submissions/e5ac7d81-b63e-4954-9b4d-5f72f6fef6b9

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_b3.hex_26.Thm_P2M_PIW_NormChiNBi_divN_zero__073d75da790d
import Theorems.hex_92.hex_65.Thm_PIW_NormChiNBi_divN_add_mul
import Theorems.hex_2e.hex_f3.Thm_PIW_NormChiNBi_term_step
import Theorems.hex_66.hex_59.Thm_PIW_NormChiNBi_sum_step
import Theorems.hex_08.hex_6f.Thm_PIW_NormChiNBi_nxt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PIW.NormChiNBi
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) : Formalism.L2.SG.NormCut.ChiNBi X := by
  intro κ k₁ k₂ hκ h₁ h₂ hf hv
  obtain ⟨t, ht, hS⟩ := sum_step X.B.I X.B.g
    (fun a => hA X.B.I (X.f0 a) (X.B.I.fmat (k₁ * κ * k₂) *ᵥ nxt X.e0 X.z0 a))
    (fun a => hA X.B.I (X.f0 a) (X.B.I.fmat κ *ᵥ nxt X.e0 X.z0 a))
    (fun a => term_step X.B.I X.B.g hκ h₁ h₂ (X.vectorsInLattice.1 a).2 (nxt_mem X a) (hf a) (hv a))
  unfold Formalism.L2.SG.TermOp.chiN
  rw [hS]
  rcases Nat.eq_zero_or_pos X.B.g with h0 | hpos
  · rw [h0, divN_zero', divN_zero']
  · rw [divN_add_mul X.B.I hpos.ne', X.psiEf_add, X.psiEf_int t ht, mul_one]
end PIW.NormChiNBi
