-- Prove2me | solution 1 for GlobalTheory.FrobLiftUnr.max_unramified_eq_adjoin_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:40.988938+00:00
-- url     : https://prove2.me/submissions/24cb0764-99d7-447d-b9f8-e6ea88f64e95

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_7e.hex_56.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtE
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemIner
import Theorems.hex_b6.hex_cc.Thm_GlobalTheory_FrobLiftUnr_qK_bot
import Theorems.hex_32.hex_84.Thm_GlobalTheory_FrobLiftUnr_max_unramified_le_unramified_ext
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eq_Kn_of_norm
import Theorems.hex_0f.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_le_Kn_of_le_Kur
import Theorems.hex_aa.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_of_le
import Theorems.hex_19.hex_34.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finrank_eq_degLK_mul
import Theorems.hex_9c.hex_9c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKGal GlobalTheory.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobLiftUnr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobLiftUnr
theorem _root_.solution (K' : FinExt l) : ∃ d : ℕ, 0 < d ∧
    K0 K' = IntermediateField.adjoin ℚ_[l] {ζ : Om l | ζ ^ (l ^ d - 1) = 1} := by
  have hQ : FiniteDimensional ℚ_[l] ((⊥ : IntermediateField ℚ_[l] (Om l))) := inferInstance
  have hK' : FiniteDimensional ℚ_[l] K'.1 := K'.2
  have hM : FiniteDimensional ℚ_[l] (K0 K') :=
    ReciprocityTheory.DiscreteGroups.LocalClassField.finDim_of_le l hK' (inf_le_left : K0 K' ≤ K'.1)
  obtain ⟨N, hN, hMN⟩ := ReciprocityTheory.DiscreteGroups.LocalClassField.exists_le_Kn_of_le_Kur hQ hM (max_unramified_le_unramified_ext K')
  have hbot : (⊥ : IntermediateField ℚ_[l] (Om l)) ≤ K0 K' := bot_le
  have hd := ReciprocityTheory.DiscreteGroups.LocalClassField.degLK_pos (p := l) (K := (⊥ : IntermediateField ℚ_[l] (Om l))) hM
  have heq := ReciprocityTheory.DiscreteGroups.LocalClassField.eq_Kn_of_norm l ((⊥ : IntermediateField ℚ_[l] (Om l))) hQ hbot hd
    (ReciprocityTheory.DiscreteGroups.LocalClassField.finrank_eq_degLK_mul hbot hM)
    (fun x hx => ReciprocityTheory.DiscreteGroups.LocalClassField.norm_Kn l ((⊥ : IntermediateField ℚ_[l] (Om l))) hQ hN (hMN hx))
  refine ⟨_, hd, heq.trans ?_⟩
  unfold ReciprocityTheory.DiscreteGroups.LocalClassField.Kn
  rw [qK_bot]
  exact bot_sup_eq _
end GlobalTheory.FrobLiftUnr
