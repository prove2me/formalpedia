-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T15:18:40.911182+00:00
-- url     : https://prove2.me/submissions/01fb44e6-55a0-41a8-8884-88fe32a09417

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_58.hex_bb.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_stabilizer_image_hyperbolic
import Theorems.hex_f4.hex_35.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_rat_lag
import Theorems.hex_30.hex_f6.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_exists_gl_block
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_mul_cols_block
import Theorems.hex_38.hex_5c.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_mul_sum_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fe.hex_0c.Thm_GlobalTheory_RegSW_mul_jX
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_ThK_Dbl_Law_rat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_add



set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
namespace GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
theorem _root_.solution (d : HypDec T T₀ r) {jT : Matrix (Fin T'.rank) (Fin T.rank) D.host.E}
    {j₀ : Matrix (Fin T'.rank) (Fin T₀.rank) D.host.E} {d' : HypDec T' (zeroSp D) (r + T₀.rank)}
    {ι : GA D T × GA D T₀ →* GA D T'} {m : stab d →* GA D T₀} (hE : IsEmb jT j₀ ι) (hL : IsLag d jT j₀ d')
    (hM : IsLevi0 d m) (p : stab d) : ∃ B : Matrix.GeneralLinearGroup (Fin (r + T₀.rank)) (AE D),
      mt T' (ι ((p : GA D T), m p)) ⬝ d'.jX = d'.jX ⬝ B.1 ∧
      Matrix.GeneralLinearGroup.det B =
        Matrix.GeneralLinearGroup.det (onX d p) * Matrix.GeneralLinearGroup.det (matHom T₀ (m p)) := by
  obtain ⟨B, hB, hdet⟩ := exists_gl_block (onX d p) (matHom T₀ (m p)) (d.pX ⬝ (mt T p ⬝ d.j0))
  refine ⟨B, ?_, hdet⟩
  have hJ : d'.jX = (Matrix.fromCols (rat jT ⬝ d.jX) (rat jT ⬝ d.j0 + rat j₀)).submatrix id finSumFinEquiv.symm := by
    rw [HypDec.jX, hL, rat_lag, rat_mul, rat_add, rat_mul]; rfl
  have h0 : mt T p ⬝ d.j0 = d.jX ⬝ (d.pX ⬝ (mt T p ⬝ d.j0)) + d.j0 ⬝ mt T₀ (m p) := by
    rw [hM p]; exact stabilizer_image_hyperbolic d p
  obtain ⟨e1, e2⟩ := hE (p : GA D T) (m p)
  rw [hB, hJ]
  refine mul_cols_block _ _ _ _ _ _ ?_ ?_
  · rw [cancel₂ e1, Matrix.mul_assoc, mul_jX d p, Matrix.mul_assoc]
  · exact mul_sum_eq e1 e2 h0
end GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
