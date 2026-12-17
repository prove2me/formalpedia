-- Prove2me | solution 1 for P2M_GlobalTheory_PolDeg_TautBaseModel____add_right_89d3741d5163
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:36.976509+00:00
-- url     : https://prove2.me/submissions/0a1c6eb3-1195-454f-a875-7317db02363a

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)
namespace GlobalTheory.PolDeg.TautBaseModel
theorem _root_.solution (a a' a'' : Fin T.r → ℤ) (z J) (hJ : Good T.M.L z J) :
    val (T.τ₀ a (a' + a'')) (𝟙 _) z J * cubV T.cub z J (T.c₀ a) (T.c₀ a') (T.c₀ a'') =
      val (T.τ₀ a a') (𝟙 _) z J * val (T.τ₀ a a'') (𝟙 _) z J := by
  have h := isCub_cubV T.cub hJ
  rw [T.τ₀_symm a _ z J hJ, T.τ₀_symm a a' z J hJ, T.τ₀_symm a a'' z J hJ, h.s01, h.s12]
  exact T.τ₀_add a' a'' a z J hJ
end GlobalTheory.PolDeg.TautBaseModel
