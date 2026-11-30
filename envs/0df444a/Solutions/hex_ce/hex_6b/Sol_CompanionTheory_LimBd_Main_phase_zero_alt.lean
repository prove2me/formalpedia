-- Prove2me | solution 1 for CompanionTheory.LimBd.Main.phase_zero_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:24.392399+00:00
-- url     : https://prove2.me/submissions/ec1f92fe-1c58-456e-9f86-bd2e6e4758b6

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_b5.hex_72.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_BetaAtInfinityZero
import Theorems.hex_fa.hex_a5.Thm_CompanionTheory_LimBd_Main_inner_translate
import Theorems.hex_75.hex_36.Thm_CompanionTheory_LimBd_Main_capelli_inequivalence
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_05.hex_40.Thm_CompanionTheory_LimBd_SchurHpk_schur_inequiv
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_36.hex_07.Thm_Formalism_FourierDecayAlt_P_B6_hsInner_smul_left
import Theorems.hex_b8.hex_e8.Thm_Formalism_FourierDecayAlt_P_B6_hsInner_smul_right
import Theorems.hex_c7.hex_96.Thm_PI_UnitaryGroupMassFormula_CapelliEig_unitary_Hecke_group
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt PI.UpqRep Matrix CompanionTheory.LimBd.SchurHpk MeasureTheory
open scoped InnerProductSpace
namespace CompanionTheory.LimBd.Main
theorem _root_.solution : PhZero := by
  intro hE k r Wp Wq _ _ _ _ _ _ D ε μ μ' φ φ' T T' hφ hφ' hne p hp
  obtain ⟨H, i1, i2, i3, σ, v, w, hμ, hσ, -, -, hφG⟩ := hφ
  obtain ⟨H', j1, j2, j3, σ', v', w', hμ', hσ', -, -, hφG'⟩ := hφ'
  have hR := isURepOn_of_ds hσ
  have grp := PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r
  set a : B.Mat k r := (Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ with ha'
  set b : B.Mat k r := Matrix.of p.2.2 * Matrix.of p.2.1 with hb'
  have ha : a ∈ UH (Hpk k r) := (grp _ (grp _ hp.1.1).2.1).2.2 _ (grp _ hp.2.1.1).2.1
  have hb : b ∈ UH (Hpk k r) := (grp _ hp.2.2.2.1).2.2 _ hp.2.2.1.1
  have hμG : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) D.μG :=
    ⟨P.B5.haar_sigmaFinite D.haarG, D.haarG.ne_zero, D.haarG.conc, D.haarG.left⟩
  have hz := (schur_inequiv hσ hσ' (capelli_inequivalence hE k r ε ε μ μ' H H' σ σ' hμ hμ' hσ hσ' hne) hμG
    (σ b v) (σ a⁻¹ w) v' w').2
  set S : Wq →L[ℂ] Wp := (D.π (Matrix.of p.1.1)).comp (T.comp (D.π' (Matrix.of p.2.1)⁻¹))
  unfold B.Ph
  rw [← zero_mul (B.hsInner S T'), ← hz, ← integral_mul_const]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ g ∂D.μG, Matrix.of g ∈ B.GV k r := D.haarG.conc
  filter_upwards [hae] with g hg
  have e1 : B.sgs p (Matrix.of g) = a * Matrix.of g * b := by
    simp only [B.sgs, ha', hb', Matrix.mul_assoc]
  have hm : a * Matrix.of g * b ∈ UH (Hpk k r) := (grp _ ((grp _ ha).2.2 _ hg)).2.2 _ hb
  have e2 : B.rho D p (fun g => φ g • T) (Matrix.of g) = φ (a * Matrix.of g * b) • S := by
    simp only [B.rho, e1, S, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  rw [e2, P.B6.hsInner_smul_left, P.B6.hsInner_smul_right, hφG _ hm, hφG' _ hg, inner_translate hR ha hg hb,
    ← mul_assoc]
  rfl
end CompanionTheory.LimBd.Main
