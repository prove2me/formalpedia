-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.ge_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:21.809636+00:00
-- url     : https://prove2.me/submissions/1ebed2f1-6d96-4b24-bba1-6e30d02fdb9f

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_30.hex_64.Thm_UpperTheory_G2_RowLab_Hyp_not_mm_two
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Hyp
variable {C : Type} [Field C] {V : VF C}
namespace UpperTheory.G2.RowLab.Hyp
theorem _root_.solution [CharZero C] (h2 : V.l ≠ 2) : V.Ge 0 (2 : C)⁻¹ := by
  have h1 : V.v (2 : C) = 0 := le_antisymm (not_lt.mp (not_mm_two h2)) (by exact_mod_cast VF.ge_natCast (V := V) 2)
  have h3 := V.v.map_mul (2 : C) 2⁻¹
  rw [mul_inv_cancel₀ two_ne_zero, V.v.map_one, h1, zero_add] at h3
  unfold VF.Ge
  rw [← h3]; rfl
end UpperTheory.G2.RowLab.Hyp
