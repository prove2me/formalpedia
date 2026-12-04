-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.herbrand_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:45.61211+00:00
-- url     : https://prove2.me/submissions/8b39b85e-c5a0-4348-9de0-7c41332ae205

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_16.hex_27.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Herbrand
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Theorems.hex_ac.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_h_int
import Theorems.hex_9d.hex_22.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_h_mul
import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_10.hex_92.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_herbrand_layerU
import Theorems.hex_dd.hex_26.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ker_vLayer
import Theorems.hex_6e.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerUIncl_injective
import Theorems.hex_48.hex_6f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayer_surjective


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
    [(subG p K L).Normal] [Fintype (GalLK p K L)] (g₀ : GalLK p K L) (hg : ∀ g, g ∈ Subgroup.zpowers g₀) :
    Herbrand.HFin (layer p K L).rho g₀ ∧ Herbrand.h (layer p K L).rho g₀ = degLK p K L := by
  have he : 0 < eK p L := eK_pos p L hL
  obtain ⟨hU, hU1⟩ := herbrand_layerU hK hL h g₀ hg
  obtain ⟨hZ, -, -, hZ1⟩ := Herbrand.h_int (trivRep (GalLK p K L) ℤ).rho (fun _ _ => rfl) g₀
  obtain ⟨h1, h2⟩ := Herbrand.h_mul (layerU p K L).rho (layer p K L).rho (trivRep (GalLK p K L) ℤ).rho g₀
    (layerUIncl p K L).u.toAddMonoidHom (vLayer p K L).u.toAddMonoidHom (layerUIncl_injective p)
    (fun x => by
      have := ker_vLayer p he h
      exact (LinearMap.mem_ker.symm.trans (by rw [this])).trans LinearMap.mem_range)
    (vLayer_surjective p he h) (fun c a => (layerUIncl p K L).equiv c a)
    (fun c b => (vLayer p K L).equiv c b) hU hZ
  refine ⟨h1, ?_⟩
  rw [h2, hU1, one_mul]
  exact hZ1
end ReciprocityTheory.DiscreteGroups.LocalClassField
