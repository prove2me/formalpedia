-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.valAt0_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:21.971887+00:00
-- url     : https://prove2.me/submissions/42d9f561-1378-4bad-b74c-2d6fdaf5ee03

import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4e.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationAtUnit
import Theorems.hex_e2.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ValuationAtUnit_valueAtZero_unique_of_stalk_reading

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
theorem _root_.solution {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))}
    (P : Geo.Tor.PELUnif (maximalIdeal V) t) (ϖ : V) (hϖ : Irreducible ϖ)
    (v : AddValuation (FractionRing V) (WithTop ℚ)) (hv : ValOver ϖ (FractionRing V) v) {k : ℕ}
    (F : Fam P.D.toPre (FractionRing V) k) (x x' : FractionRing V)
    (hx : ValAt0 P.D (FractionRing V) v k F x) (hx' : ValAt0 P.D (FractionRing V) v k F x') : x = x' := by
  classical
  obtain ⟨x₁, h₁, s₁⟩ := hx
  obtain ⟨x₂, h₂, s₂⟩ := hx'
  obtain rfl : x₁ = x₂ := funext fun α => valueAtZero_unique_of_stalk_reading (h₁ α) (h₂ α)
  by_contra hne
  have hd : x - x' ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (fun h => hd ((AddValuation.top_iff v).1 h))
  obtain ⟨S₁, hS₁⟩ := s₁ (r + 1)
  obtain ⟨S₂, hS₂⟩ := s₂ (r + 1)
  have a₁ := hS₁ (S₁ ∪ S₂) Finset.subset_union_left
  have a₂ := hS₂ (S₁ ∪ S₂) Finset.subset_union_right
  have key : x - x' = (x - ∑ α ∈ S₁ ∪ S₂, x₁ α) - (x' - ∑ α ∈ S₁ ∪ S₂, x₁ α) := by ring
  have hle := AddValuation.map_sub v (x - ∑ α ∈ S₁ ∪ S₂, x₁ α) (x' - ∑ α ∈ S₁ ∪ S₂, x₁ α)
  rw [← key, ← hr] at hle
  have := le_trans (le_min a₁ a₂) hle
  rw [WithTop.coe_le_coe] at this
  linarith
end ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
