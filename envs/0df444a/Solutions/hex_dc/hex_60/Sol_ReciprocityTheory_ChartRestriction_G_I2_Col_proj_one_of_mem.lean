-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.proj_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:15.68112+00:00
-- url     : https://prove2.me/submissions/c671b5ee-35e5-49a4-8f96-9efeed40ecad

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_06.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_e
import Theorems.hex_be.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_rsmul_l
import Theorems.hex_c2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {K : Submodule ℝ (Vsp X.dim)} (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
    {a : Vsp X.dim} (ha : a ∈ K) : p1 K a = a := by
  have hrep := (ob K).sum_repr ⟨a, ha⟩
  have ha' : a = ∑ k, ((ob K).repr ⟨a, ha⟩ k) • e K k := by
    have := congrArg Subtype.val hrep
    simpa [e] using this.symm
  have hz : ∀ k, z K k a = ((ob K).repr ⟨a, ha⟩ k : ℂ) := by
    intro k
    conv_lhs => rw [ha']
    simp only [z, Hf_sum_l, Hf_rsmul_l, Hf_e hK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  conv_rhs => rw [ha']
  simp only [p1, hz, Complex.coe_smul]
end ReciprocityTheory.ChartRestriction.G.I2.Col
