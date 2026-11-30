-- Prove2me | solution 1 for SumProduct.torsionOrder_eq_two_of_totallyReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:02:04.875892+00:00
-- url     : https://prove2.me/submissions/bc9e873d-9bc9-4529-8358-98bfef3d28cf

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0a.hex_44.Def_SumProduct_Blichfeldt
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_19.hex_6b.Def_SumProduct_CubeSectionHensley
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Theorems.hex_50.hex_ce.Thm_SumProduct_torsion_eq_pm_one_of_totallyReal
import Theorems.hex_d4.hex_29.Thm_SumProduct_mem_boxMult
import Theorems.hex_de.hex_2e.Thm_SumProduct_mem_cubeSection
attribute [local simp] SumProduct.mem_boxMult
attribute [local simp] SumProduct.mem_cubeSection



set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open scoped Classical
open NumberField NumberField.Units
namespace SumProduct
theorem _root_.solution {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] : torsionOrder K = 2 := by
  classical
  letI : Fintype (torsion K) := Fintype.ofFinite (torsion K)
  change Nat.card (torsion K) = 2
  rw [Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  exact torsion_eq_pm_one_of_totallyReal x
end SumProduct
