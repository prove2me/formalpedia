-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes.lStar_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:08.048158+00:00
-- url     : https://prove2.me/submissions/ce6c8f5d-b7b8-488e-b026-90f2a4bcfcd7

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
namespace GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 0 < LevelStarExponents.lStar L := by
  have hm : (0 : ℝ) < D.R.m := by have := D.R.two_le_m; exact_mod_cast (by omega : 0 < D.R.m)
  have hk : (0 : ℝ) < D.R.k := by
    have := D.R.m_add_three_le_k; exact_mod_cast (by omega : 0 < D.R.k)
  have hn : (0 : ℝ) < D.R.n := by unfold Ranks.n; positivity
  have hx : 0 < L.sc.x := by have := L.sc.one_lt_alt; linarith
  have hL : 0 < L.sc.L := by unfold Scale.L; positivity
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hS := L.Sc_pos
  unfold LevelStarExponents.lStar
  positivity
end GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
