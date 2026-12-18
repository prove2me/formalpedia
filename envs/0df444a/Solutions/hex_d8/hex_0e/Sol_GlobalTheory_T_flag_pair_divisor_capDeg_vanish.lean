-- Prove2me | solution 1 for GlobalTheory.T.flag_pair_divisor_capDeg_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:37:02.910038+00:00
-- url     : https://prove2.me/submissions/856b0a23-dc14-4f37-b859-fb39eb1b0269

import Mathlib
import Definitions.hex_1e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorCapDegVanish
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_1c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorCapDegVanishStatement
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_56.hex_94.Thm_GlobalTheory_FlagRankTwoStar_capDeg_rank_two_rel
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (W W' : B.X.Modules) (ψ : B.GenIso W W') (R R' : GlobalTheory.Vert.Model.FlagPair ψ 2) (y : PicSym B.X), B.capDeg_vp p (GlobalTheory.Vert.Model.toQ (R.div 1).cls - GlobalTheory.Vert.Model.toQ (R'.div 0).cls) ((c1 (R.fl.root 0) (R.fl.isLB_root 0) - c1 (R'.fl.root 0) (R'.fl.isLB_root 0)) * y) + B.capDeg_vp p (GlobalTheory.Vert.Model.toQ (R.div 0).cls - GlobalTheory.Vert.Model.toQ (R'.div 0).cls) ((c1 (R'.fl'.root 1) (R'.fl'.isLB_root 1) - c1 (R.fl'.root 0) (R.fl'.isLB_root 0)) * y) = 0 := by
  first | exact @GlobalTheory.FlagRankTwoStar.capDeg_rank_two_rel | exact GlobalTheory.FlagRankTwoStar.capDeg_rank_two_rel | (intros; apply GlobalTheory.FlagRankTwoStar.capDeg_rank_two_rel <;> assumption)
end _root_.GlobalTheory.T
