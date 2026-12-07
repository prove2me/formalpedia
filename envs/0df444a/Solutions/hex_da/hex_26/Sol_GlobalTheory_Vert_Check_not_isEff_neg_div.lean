-- Prove2me | solution 1 for GlobalTheory.Vert.Check.not_isEff_neg_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:26.603963+00:00
-- url     : https://prove2.me/submissions/3d258bd2-bf2c-4ed8-a9e3-14319cecb3b1

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_Vert_Model_ofEff_injective
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
namespace GlobalTheory.Vert.Check
theorem _root_.solution {g : O} (hg : g ≠ 0) (hm : g ∈ maximalIdeal O) :
    ¬ IsEff (-Z.div g hg) := by
  rintro ⟨I, hI⟩
  have h : ofEff (I * Z.effConst g hg) = ofEff 1 := by
    rw [ofEff_mul, hI, ofEff_one]; exact neg_add_cancel _
  have h' := congrArg Subtype.val (ofEff_injective h)
  obtain ⟨x, hx⟩ := Z.exists_notMem_gen
  have hx' : x ∈ (Z.effConst g hg).1.support :=
    ((EffCartierData.principal (Z.const g) (Z.isRegularFn_const hg)).mem_support_iff ⟨⟩
      (show x ∈ (⊤ : Z.X.Opens) from trivial)).2 (Z.gen_eq_basicOpen hg hm ▸ hx)
  have hx'' : x ∈ (I * Z.effConst g hg).1.support := Or.inr hx'
  rw [h', Submonoid.coe_one, Scheme.IdealSheafData.one_eq_top,
    Scheme.IdealSheafData.support_top] at hx''
  exact hx''.elim
end GlobalTheory.Vert.Check
