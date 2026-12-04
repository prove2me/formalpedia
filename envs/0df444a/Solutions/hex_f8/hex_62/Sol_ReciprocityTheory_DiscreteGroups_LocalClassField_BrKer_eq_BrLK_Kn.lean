-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.BrKer_eq_BrLK_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:33.159277+00:00
-- url     : https://prove2.me/submissions/c921c681-04c7-48cb-8212-18de68ded33c

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_ac.hex_53.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Brauer
import Theorems.hex_ba.hex_ce.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_BrLK_Kn_le_BrKer
import Theorems.hex_3d.hex_80.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrKer_le
import Theorems.hex_cb.hex_b1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrLK
import Theorems.hex_9d.hex_2d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_h2_unramified_layer
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] : BrKer h = BrLK p K (Kn p K (degLK p K L)) := by
  have hn : 0 < degLK p K L := degLK_pos hL
  obtain ⟨hfin, hcard⟩ := card_BrKer_le hK hL h
  have hle := BrLK_Kn_le_BrKer hK hL h
  have hc : Nat.card (BrLK p K (Kn p K (degLK p K L))) = degLK p K L := by
    rw [card_BrLK, card_h2_unramified_layer hK hn]
  have hset : (BrLK p K (Kn p K (degLK p K L)) : Set (Br p K)) = (BrKer h : Set (Br p K)) := by
    refine Set.eq_of_subset_of_ncard_le hle ?_ hfin
    show Nat.card (BrKer h) ≤ Nat.card (BrLK p K (Kn p K (degLK p K L)))
    rw [hc]; exact hcard
  exact (SetLike.coe_injective hset).symm
end ReciprocityTheory.DiscreteGroups.LocalClassField
