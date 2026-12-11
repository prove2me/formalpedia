-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.mem_glSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:49:55.608036+00:00
-- url     : https://prove2.me/submissions/25a6e688-0bb5-44ee-a2d2-d61bf4607281

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fd.hex_d6.Thm_GlobalTheory_DualDivU_entry_mem
import Theorems.hex_bb.hex_7c.Thm_GlobalTheory_DualDivU_exists_glint
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution (k : GL (Fin n) (Af E)) :
    k ∈ GlobalTheory.GLIntegral.glSub (GlobalTheory.GLIntegral.intSubring E) ↔
      ∀ v, GeneralLinearGroup.map (pLoc E v) k ∈ GlobalTheory.LFun.KGL v n := by
  constructor
  · rintro ⟨h1, h2⟩ v
    obtain ⟨U, hU, e⟩ := GlobalTheory.DualDivU.exists_glint (Ov E v)
      (GeneralLinearGroup.map (pLoc E v) k).val (GeneralLinearGroup.map (pLoc E v) k)⁻¹.val
      (congrArg Units.val (mul_inv_cancel _)) (congrArg Units.val (inv_mul_cancel _)) (fun i j => h1 i j v) (fun i j => by
        have := h2 i j v
        rw [← map_inv]
        exact this)
    rwa [← Units.ext e]
  · intro h
    refine ⟨fun i j v => GlobalTheory.DualDivU.entry_mem _ (h v) i j, fun i j v => ?_⟩
    have := GlobalTheory.DualDivU.entry_mem _ (Subgroup.inv_mem _ (h v)) i j
    rw [← map_inv] at this
    exact this
end GlobalTheory.CompanionTheory.FinDiscN
