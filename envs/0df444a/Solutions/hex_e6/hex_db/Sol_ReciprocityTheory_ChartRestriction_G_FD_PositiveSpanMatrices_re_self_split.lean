-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.PositiveSpanMatrices.re_self_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:55:04.108303+00:00
-- url     : https://prove2.me/submissions/e6db6a15-1971-4636-bed3-45e5d0063b89

import Definitions.hex_f3.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ExistsUnitaryBasisSameFlag
import Definitions.hex_50.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnitaryComplementMoveOfIsotropic
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_92.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PositiveSpanMatrices
import Theorems.hex_85.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_sum_split
import Theorems.hex_51.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_re_self
import Theorems.hex_a7.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_sgn_castLE
import Theorems.hex_34.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_sgn_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.PositiveSpanMatrices
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.PositiveSpanMatrices
theorem _root_.solution {x : Frame X.Ψ r} (hx : X.IsOrtho x) (τ : X.Ψ) (hdet : (mat x τ).det ≠ 0)
    (y : Fin r → ℂ) : (hermC τ.1 X.Gm y y).re = Pos X x τ y - Neg X x τ y := by
  rw [re_self X hx τ hdet y, sum_split X.p0_le]
  simp only [sgn_castLE X, sgn_kap X, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  unfold Pos Neg
  ring
end ReciprocityTheory.ChartRestriction.G.FD.PositiveSpanMatrices
