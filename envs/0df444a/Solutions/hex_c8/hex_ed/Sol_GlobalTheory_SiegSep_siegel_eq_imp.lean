-- Prove2me | solution 1 for GlobalTheory.SiegSep.siegel_eq_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:46:57.94364+00:00
-- url     : https://prove2.me/submissions/8709cac4-edf7-46a6-84b5-e984d011e3ae

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_8e.hex_76.Thm_GlobalTheory_SiegSep_exp_siegel_ord
import Theorems.hex_c8.hex_25.Thm_GlobalTheory_SiegSep_expo_inj
import Theorems.hex_65.hex_17.Thm_GlobalTheory_SiegSep_norm_facts
import Theorems.hex_25.hex_82.Thm_GlobalTheory_SiegSep_isAdmissibleSmoothingFactor_of_emod_index
import Theorems.hex_39.hex_2c.Thm_GlobalTheory_SiegSep_siegel_norm
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε)
    {c M : ℕ} (hM : 0 < M) (hc : 1 < c) (h6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) {a b a' b' : ℤ}
    (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) (hab' : ¬ ((M : ℤ) ∣ a' ∧ (M : ℤ) ∣ b'))
    (h : siegel T c ![(a : ℚ) / M, (b : ℚ) / M] = siegel T c ![(a' : ℚ) / M, (b' : ℚ) / M]) :
    a % M = a' % M ∨ a % M + a' % M = M := by
  rw [siegel_norm T hM hc h6 hcM hab, siegel_norm T hM hc h6 hcM hab'] at h
  obtain ⟨ta, -, ha, -⟩ := norm_facts hM hab
  obtain ⟨ta', -, ha', -⟩ := norm_facts hM hab'
  have o1 := exp_siegel_ord ε T c M _ _ hM ha (isAdmissibleSmoothingFactor_of_emod_index hM hc h6 hcM hab)
  have o2 := exp_siegel_ord ε T c M _ _ hM ha' (isAdmissibleSmoothingFactor_of_emod_index hM hc h6 hcM hab')
  rw [h] at o1
  have e1 := o1.2 _ o2.1
  have e2 := o2.2 _ o1.1
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have e3 : (expo c M (a % M).toNat : ℚ) = expo c M (a' % M).toNat := by
    have := le_antisymm e1 e2
    rwa [div_left_inj' hMq.ne'] at this
  have e4 : expo c M (a % M).toNat = expo c M (a' % M).toNat := by exact_mod_cast e3
  rcases expo_inj c M _ _ hc hcM ha ha' e4 with h5 | h5
  · left; rw [← ta, ← ta', h5]
  · right; rw [← ta, ← ta']; exact_mod_cast h5
end GlobalTheory.SiegSep
