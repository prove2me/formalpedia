-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.sH_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:40.365095+00:00
-- url     : https://prove2.me/submissions/38764703-2b3a-4452-80da-a85c94ffe85f

import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
import Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_T0_ratio_self
import Theorems.hex_68.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_T0_sac_self
import Theorems.hex_d6.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_T0_sac_succAbove
import Theorems.hex_7a.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_sH_eq
import Theorems.hex_f9.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_algC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (c : ι) (i : Fin d.D) :
    ∑ j, d.sH c (X (i.succ, j)) * algebraMap (Ω c) (OmS (Ω c) d.D d.N)
      (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c)) = 0 := by
  have hr : ∀ j, algebraMap (Ω c) (OmS (Ω c) d.D d.N) (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c)) =
      algebraMap (MvPolynomial (SVar d.D d.N) (Ω c)) (OmS (Ω c) d.D d.N)
        (C (ratio (Ω := Ω c) (d.w j c) (d.w (d.jc c) c))) := fun j => (d.algC c _).symm
  have hx : ∀ k, ratio (Ω := Ω c) (d.w ((d.jc c).succAbove k) c) (d.w (d.jc c) c) = d.x c k :=
    fun k => rfl
  simp_rw [hr, d.sH_eq, ← map_mul, ← map_sum]
  rw [Fin.sum_univ_succAbove _ (d.jc c)]
  simp only [sHp, MvPolynomial.aeval_X, pImg, sac_self, sac_succAbove, ratio_self (hd.w_base c),
    Fin.succ_ne_zero, if_false, hx, MvPolynomial.C_1, mul_one, neg_add_cancel, map_zero]
end ReciprocityTheory.ChartRestriction.G.T0.Data
