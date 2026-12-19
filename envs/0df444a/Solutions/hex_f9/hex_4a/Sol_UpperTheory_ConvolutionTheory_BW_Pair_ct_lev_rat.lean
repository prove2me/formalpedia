-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Pair.ct_lev_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:01:43.813485+00:00
-- url     : https://prove2.me/submissions/869223ea-c6cd-43de-b4cc-1cc46a53960c

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr
import Theorems.hex_17.hex_d9.Thm_UpperTheory_blockDiagonal_eq_leviEmbedding
import Theorems.hex_18.hex_97.Thm_UpperTheory_blockEmbedding_finiteAdelicGL_compat_continuous
import Theorems.hex_db.hex_15.Thm_UpperTheory_constantTerm_levi_rational_left_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}
namespace UpperTheory.ConvolutionTheory.BW.Pair
theorem _root_.solution {φ : AdelicGLn.AdelicGL E (r + s) → ℂ} (hφ : AutomorphicForm.IsLeftInvariant φ)
    (γ₁ : GL (Fin r) E) (γ₂ : GL (Fin s) E) (x : AdelicGLn.AdelicGL E r) (m : AdelicGLn.AdelicGL E s) :
    AutomorphicForm.constantTerm r φ (lev (Ad E) r s (AdelicGLn.diagonal E r γ₁ * x, AdelicGLn.diagonal E s γ₂ * m)) =
      AutomorphicForm.constantTerm r φ (lev (Ad E) r s (x, m)) := by
  rw [← UpperTheory.constantTerm_levi_rational_left_invariant E r s φ hφ γ₁ γ₂ (lev (Ad E) r s (x, m)), ← Prod.mk_mul_mk, map_mul, ← UpperTheory.blockDiagonal_eq_leviEmbedding]
  congr 2
  rw [UpperTheory.V.Af.Fin.blk, UpperTheory.V.Af.Fin.blk, map_mul, (UpperTheory.blockEmbedding_finiteAdelicGL_compat_continuous E _ _ _).2.1, (UpperTheory.blockEmbedding_finiteAdelicGL_compat_continuous E _ _ _).2.1]
end UpperTheory.ConvolutionTheory.BW.Pair
