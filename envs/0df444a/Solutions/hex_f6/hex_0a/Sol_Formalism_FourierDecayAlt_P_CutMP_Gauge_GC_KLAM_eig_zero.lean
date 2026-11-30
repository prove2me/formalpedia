-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.eig_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:45.211833+00:00
-- url     : https://prove2.me/submissions/17bb0bbc-8982-4752-981e-f12d783d4c60

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_5b.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_projL_eig
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
theorem _root_.solution {W ι : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι] (S : ι → Submodule ℂ W)
    (hS : ⨆ τ, S τ = ⊤) (C : ℂ → W →ₗ[ℂ] W) (x : ι → ℂ → ℂ) (hC : ∀ τ Y, ∀ w ∈ S τ, C Y w = x τ Y • w)
    (μ : ℂ → ℂ) (hsep : ∀ τ, ∃ Y, x τ Y ≠ μ Y) {u : W} (hu : ∀ Y, C Y u = μ Y • u) : u = 0 := by
  classical
  choose Y hY using hsep
  set l := (Finset.univ : Finset ι).toList with hl
  have hzero : ∀ w, projL C x Y l w = 0 := by
    intro w
    have hw : w ∈ ⨆ τ, S τ := by rw [hS]; trivial
    induction hw using Submodule.iSup_induction' with
    | mem τ' w hw =>
      rw [projL_eig C x Y l (x τ') (fun Y' => hC τ' Y' w hw)]
      have : (l.map fun τ => x τ' (Y τ) - x τ (Y τ)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        exact ⟨τ', by simp [hl], by simp⟩
      rw [this, zero_smul]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  have h1 := projL_eig C x Y l μ hu
  rw [hzero] at h1
  have hp : (l.map fun τ => μ (Y τ) - x τ (Y τ)).prod ≠ 0 := by
    apply List.prod_ne_zero
    rw [List.mem_map]
    rintro ⟨τ, -, h0⟩
    exact hY τ (sub_eq_zero.1 h0).symm
  exact (smul_eq_zero.1 h1.symm).resolve_left hp
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
