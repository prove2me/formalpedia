-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.valueAtZero_unique_of_stalk_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:39.494921+00:00
-- url     : https://prove2.me/submissions/9b45bba5-b74e-4dce-935a-a67bd2a28fe5

import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4e.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationAtUnit
import Theorems.hex_e3.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ValuationAtUnit_eq_of_gs_eq
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
theorem _root_.solution {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ}
    {α : D.toPre.X} {s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))} {c c' : F}
    (h : Val0 D F k α s c) (h' : Val0 D F k α s c') : c = c' := by
  obtain ⟨τ, -, cτ, eτ⟩ := h
  obtain ⟨τ', -, cτ', eτ'⟩ := h'
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of F)) := inferInstanceAs (Nonempty (PrimeSpectrum F))
  choose J hJ using fun χ : Spec (CommRingCat.of F) ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (χ z)
  have hm := Good.mem hJ (fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) (𝟙 _)
  have e := congrArg (gs (𝟙 _) z _)
    ((eτ (fun i => J (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i))).symm.trans
      (eτ' (fun i => J (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i))))
  have A := (gs_mul (𝟙 _) z _ hm _ _).symm.trans (e.trans (gs_mul (𝟙 _) z _ hm _ _))
  let r0 : Spec (CommRingCat.of F) ⟶ (TF (R := V) F).left := 𝟙 _
  have B : gs (𝟙 (Spec (CommRingCat.of F))) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) *
        (val τ r0 z J).val =
      gs (𝟙 (Spec (CommRingCat.of F))) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c') *
        (val τ' r0 z J).val := by
    convert A using 2 <;> first
      | exact (gs_res (𝟙 _) z le_top hm _).symm
      | exact (gs_unit (𝟙 _) z _ hm _).symm
  rw [val_corr hJ cτ, val_corr hJ cτ'] at B
  exact eq_of_gs_eq z c c' (mul_right_cancel₀ (Units.ne_zero _) B)
end ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
