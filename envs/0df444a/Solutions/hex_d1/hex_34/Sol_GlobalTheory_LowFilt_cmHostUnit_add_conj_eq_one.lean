-- Prove2me | solution 1 for GlobalTheory.LowFilt.cmHostUnit_add_conj_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:56:13.300317+00:00
-- url     : https://prove2.me/submissions/b76ba9e2-e7ed-45a5-a40c-30297df1bcc8

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a5.hex_f2.Thm_GlobalTheory_CharRank_bar_rt_neg
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.LowDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La}
namespace GlobalTheory.LowFilt
theorem _root_.solution (H : Host E) : H.w0 + H.bar H.w0 = 1 := by
  have h1 := congrArg H.bar H.two_weight_eq_one_add_root
  rw [map_mul, map_add, map_one, GlobalTheory.CharRank.bar_rt_neg, map_ofNat] at h1
  have h2 := H.two_weight_eq_one_add_root
  exact mul_left_cancel₀ (two_ne_zero (α := 𝓞 E)) (by linear_combination h1 + h2)
end GlobalTheory.LowFilt
