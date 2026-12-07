-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.index_normGrp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:43.858292+00:00
-- url     : https://prove2.me/submissions/f7f9ab01-885f-4ff9-93dd-e7ed7aa70b21

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Theorems.hex_df.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_char_ne_zero
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_34.hex_3e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_normGrp
import Theorems.hex_4b.hex_27.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_index_normGrp_le_step
import Theorems.hex_d1.hex_17.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_self
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : IsAbLK p K L) :
    (normGrp p K L).index ≠ 0 ∧ (normGrp p K L).index ≤ degLK p K L := by
  refine ⟨(finiteIndex_normGrp hK hL.fin hL.le).index_ne_zero, ?_⟩
  induction hn : degLK p K L using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    by_cases hall : ∀ g : GK p K, g ∈ subG p K L
    · have h1 : L ≤ K := by
        have := (subG_le_iff (L' := K) hL.le).1 fun s _ => hall s
        rwa [sup_idem] at this
      have h2 : L = K := le_antisymm h1 hL.le
      rw [h2, normGrp_self, Subgroup.index_top]
      exact hn ▸ degLK_pos hL.fin
    · push Not at hall
      obtain ⟨g, hg⟩ := hall
      obtain ⟨χ, hχ, hne⟩ := exists_char_ne_zero hL g hg
      obtain ⟨M, hM, hML, hlt, hdeg, hle⟩ := index_normGrp_le_step hK hL g χ hχ hne
      have h3 := ih _ (hn ▸ hlt) hM hML rfl
      calc (normGrp p K L).index ≤ (normGrp p M L).index * degLK p K M := hle
        _ ≤ degLK p M L * degLK p K M := Nat.mul_le_mul_right _ h3
        _ = n := by rw [← hn, hdeg, mul_comm]
end ReciprocityTheory.DiscreteGroups.LocalClassField
