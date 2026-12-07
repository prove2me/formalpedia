-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.ti_infEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:27.964213+00:00
-- url     : https://prove2.me/submissions/0e61a75c-7dac-4c2f-95a9-73fad8c40604

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
import Theorems.hex_28.hex_69.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_prodEquiv_ti
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
theorem _root_.solution (x y : archGroup ℚ 3)
    (hxy : ((y : (ArchMatrix ℚ 3)ˣ) : ArchMatrix ℚ 3) =
      archT (((x⁻¹ : archGroup ℚ 3) : (ArchMatrix ℚ 3)ˣ) : ArchMatrix ℚ 3)) :
    ti (infEmb ℚ 3 x) = infEmb ℚ 3 y := by
  apply (AdelicGLn.prodEquiv ℚ 3).injective
  rw [prodEquiv_ti, prodEquiv_infEmb, prodEquiv_infEmb]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · refine Matrix.ext fun a b => ?_
    change Units.val ((archEquiv ℚ 3).symm x)⁻¹ b a = Units.val ((archEquiv ℚ 3).symm y) a b
    rw [← map_inv]
    change (archMatrixEquiv ℚ 3).symm (((x⁻¹ : archGroup ℚ 3) : (ArchMatrix ℚ 3)ˣ) : ArchMatrix ℚ 3) b a =
      (archMatrixEquiv ℚ 3).symm ((y : (ArchMatrix ℚ 3)ˣ) : ArchMatrix ℚ 3) a b
    rw [hxy]; rfl
  · refine Matrix.ext fun a b => ?_
    change Units.val (1 : AdelicGLn.FiniteAdelicGL ℚ 3)⁻¹ b a = Units.val (1 : AdelicGLn.FiniteAdelicGL ℚ 3) a b
    rw [inv_one]
    exact congrFun (congrFun (Matrix.transpose_one (n := Fin 3) (α := FiniteAdeleRing (𝓞 ℚ) ℚ)) a) b
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
