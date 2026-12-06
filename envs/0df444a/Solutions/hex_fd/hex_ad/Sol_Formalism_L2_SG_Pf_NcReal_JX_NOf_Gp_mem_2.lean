-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Gp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:32.645596+00:00
-- url     : https://prove2.me/submissions/9b4cbec5-ad1e-42dd-be43-f12030e39bb1

import Mathlib
import Definitions.hex_0a.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MapInv
import Definitions.hex_d1.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GpHerm
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_40.hex_c5.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_aa_cancel2
import Theorems.hex_a9.hex_af.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_shape_inv
import Theorems.hex_98.hex_f9.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_shape_mul
import Theorems.hex_72.hex_af.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_gram_mem
import Theorems.hex_ac.hex_47.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_inv_diag
import Theorems.hex_c4.hex_52.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_inv_up
import Theorems.hex_e2.hex_4c.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_mem_iQ
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (xs : Fin D.R.rS → (VS D).V)
    (hup : ∀ b a : Fin D.R.rS, a < b → X0 b a = 0) (hd : ∀ a, X0 a a = 1)
    (hs : ∀ b a : Fin D.R.rS, b < a → X0 b a ∈ aaD D b * (aaD D a)⁻¹) (hxs : ∀ b, xs b ∈ aaLb X b) :
    ∀ b a, Gp D X0 xs b a ∈ aaD D b * aaD D a := by
  have hY := LatA.shape_mul X0⁻¹ (Gq D xs) (inv_up X0 hup hd) (inv_diag X0 hup hd) (LatA.shape_inv X0 hup hd hs)
    (gram_mem X xs hxs)
  intro b a
  unfold Gp
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy e a with h | h | h
  · rw [inv_up X0 hup hd a e h, star_zero, mul_zero]; exact Submodule.zero_mem _
  · subst h; rw [inv_diag X0 hup hd, star_one, mul_one]; exact hY b e
  · have hz : star (X0⁻¹ a e) ∈ aaD D a * (aaD D e)⁻¹ :=
      star_mem_iQ (show X0⁻¹ a e ∈ iQ D a e from LatA.shape_inv X0 hup hd hs a e h)
    have hYe : (X0⁻¹ * Gq D xs) b e ∈ aaD D e * aaD D b := by rw [mul_comm]; exact hY b e
    have key : star (X0⁻¹ a e) * (X0⁻¹ * Gq D xs) b e ∈ aaD D a * aaD D b := by
      rw [← LatA.aa_cancel2 e a b]; exact FractionalIdeal.mul_mem_mul hz hYe
    rw [mul_comm (aaD D b) (aaD D a), mul_comm ((X0⁻¹ * Gq D xs) b e)]
    exact key
end Formalism.L2.SG.Pf.NcReal.JX.NOf
