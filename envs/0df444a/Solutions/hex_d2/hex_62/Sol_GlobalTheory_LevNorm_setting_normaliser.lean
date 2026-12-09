-- Prove2me | solution 1 for GlobalTheory.LevNorm.setting_normaliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:47.368801+00:00
-- url     : https://prove2.me/submissions/55ee048f-9d81-43af-8781-a43692da3033

import Mathlib
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupConjugateTransposeMatrixStatement
import Definitions.hex_af.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarComplementFrameDiagModConductorStatement
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerSubConjNotMemSelfConjugatePlaceStatement
import Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugateStatement
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SettingNormaliser
import Theorems.hex_02.hex_1a.Thm_GlobalTheory_LevNorm_inst_normaliser
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_89.Thm_GlobalTheory_FlagBasis_isRefFrame_setting
import Theorems.hex_b9.hex_e6.Thm_GlobalTheory_T_scalar_complement_frame_diag_mod_conductor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis Formalism.UG
open Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar kField
open Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace GlobalTheory.LevNorm
theorem _root_.solution {D : D7} (X : HidaSetting D) (h : X.B.I = instOf D) (hρ : 1 ≤ D.R.rS) (u : D.what₂.Word) (y : X.B.I.Gf)
    (hy : ∀ x, (x ∈ X.K2 ↔ y * x * y⁻¹ ∈ X.K2) ∧ (x ∈ X.K2 → star (X.chi2 (y * x * y⁻¹)) = star (X.chi2 x))) :
    ∃ z ∈ Subgroup.center X.B.I.Gf, ∃ w ∈ Hfin X u, (∀ w' ∈ Hfin X u, w * w' = w' * w) ∧
      ∃ k ∈ X.K2, y = (X.xu u)⁻¹ * w * X.xu u * z * k := by
  obtain ⟨β, hβ, z, hz, c, hc, hs, hd⟩ := inst_normaliser D hρ X.B.I h X.B.g X.g_eq X.e0 X.f0 X.z0 X.bw X.bwd X.ew
    (isRefFrame_setting X) X.n_eq X.psiEf X.psiEf_add X.psiEf_int X.psiEf_rat y hy
  obtain ⟨w, hw, hw', x, hx, hx'⟩ := GlobalTheory.T.scalar_complement_frame_diag_mod_conductor D X u β hβ c hc hs
  refine ⟨z, hz, w, hw, hw', _, hd _ x hx hx', ?_⟩
  rw [Subgroup.mem_center_iff.1 hz]
  group
end GlobalTheory.LevNorm
