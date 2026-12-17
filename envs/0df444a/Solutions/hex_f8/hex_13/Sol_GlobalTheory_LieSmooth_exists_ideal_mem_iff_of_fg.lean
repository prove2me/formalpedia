-- Prove2me | solution 1 for GlobalTheory.LieSmooth.exists_ideal_mem_iff_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:14:41.995486+00:00
-- url     : https://prove2.me/submissions/d2038991-16e2-4ad6-911c-73e6a6b20a6f

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieSmooth
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LieSmooth
theorem _root_.solution (𝔞 : Submodule (𝓞 K) K) (hfg : 𝔞.FG) :
    ∃ (d : 𝓞 K) (I : Ideal (𝓞 K)), d ≠ 0 ∧ ∀ x : K, x ∈ 𝔞 ↔ ∃ y ∈ I, (y : K) = (d : K) * x := by
  obtain ⟨d, hd, h⟩ := FractionalIdeal.isFractional_of_fg (S := (𝓞 K)⁰) hfg
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  refine ⟨d, 𝔞.comap (LinearMap.toSpanSingleton (𝓞 K) K (d : K)⁻¹), hd0, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := h x hx
    have hy' : (y : K) = (d : K) * x := by
      rw [Algebra.smul_def] at hy
      exact hy
    refine ⟨y, ?_, hy'⟩
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
    change (y : K) * _ ∈ 𝔞
    rw [hy', mul_comm (d : K), mul_assoc, mul_inv_cancel₀ hdK, mul_one]
    exact hx
  · rintro ⟨y, hy, hy'⟩
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def] at hy
    change (y : K) * _ ∈ 𝔞 at hy
    rwa [hy', mul_comm (d : K), mul_assoc, mul_inv_cancel₀ hdK, mul_one] at hy
end GlobalTheory.LieSmooth
