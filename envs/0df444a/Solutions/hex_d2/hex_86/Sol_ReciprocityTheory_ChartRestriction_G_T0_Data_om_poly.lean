-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.om_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:47.156157+00:00
-- url     : https://prove2.me/submissions/a6685b1f-c8c8-4683-9732-954683011d63

import Definitions.hex_c3.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscBDefs
import Definitions.hex_cf.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AGFrameNonneg
import Definitions.hex_da.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_DePres
import Definitions.hex_47.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FprodNeZero
import Definitions.hex_4b.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OmPoly
import Theorems.hex_c0.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_aG_frame_nonneg
import Theorems.hex_c0.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_de_pres
import Theorems.hex_8f.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_om_is_poly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) :
    0 ≤ d.aG h d.wF hd.a4.choose ∧ (∃ a b : KTp K d.D d.N, d.IsPres hd h a b) ∧
    ∃ Om : KTp K d.D d.N, algebraMap (KTp K d.D d.N) (KTf K d.D d.N) Om = d.omE hd h ∧ Om ≠ 0 ∧
      ReciprocityTheory.MultiplicativeHeights.IsMultiHomogeneous
        (fun b : Fin (d.D + 1) => if b = 0 then 0 else 2 * (d.aG h d.wF hd.a4.choose).toNat) Om := by
  exact ⟨d.aG_frame_nonneg hd h, d.de_pres hd h, d.om_is_poly hd h⟩
end ReciprocityTheory.ChartRestriction.G.T0.Data
