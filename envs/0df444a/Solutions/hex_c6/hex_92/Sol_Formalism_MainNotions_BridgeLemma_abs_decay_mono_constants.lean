-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.abs_decay_mono_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:37:21.498796+00:00
-- url     : https://prove2.me/submissions/2ef11874-ce58-40c6-acd6-fa0dbef599ca

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_10.hex_91.Thm_Formalism_MainNotions_BridgeLemma_one_le_size_volume
import Theorems.hex_fe.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_le_loss_factor
import Theorems.hex_c3.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_local_loss_mono_constant
import Theorems.hex_fe.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base_local
import Theorems.hex_83.hex_69.Thm_Formalism_MainNotions_BridgeLemma_decay_factor_mono_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca C Ch Ch' : ℝ} (hCa : 0 ≤ Ca)
    (hC : Ca ≤ C) (hCh : Ch ≤ Ch') (H : AbsWithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch) :
    AbsWithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch' := by
  intro τ w w' hTT θ hθ W hW S hS hdeg γ p hRel θ' hθ' νR hνR hH q hq hD
  refine (H τ w w' hTT θ hθ W hW S hS hdeg γ p hRel θ' hθ' νR hνR hH q hq hD).trans ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, -⟩ := hH.1.1
  have hv0 : 0 < D.host.v := lt_of_lt_of_le one_pos hv
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hb := one_le_scale_base_local large₂
  have hpa := one_le_loss_factor large₂.sc.b D.R.m W.z W.z' γ p hb hCa
  have hpac := local_loss_mono_constant large₂.sc.b D.R.m W.z W.z' γ p hb hCa hC
  have hq1 : (Ca / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) ≤
      (C / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hC (by positivity)) _
  have hf := decay_factor_mono_height D large₂ hCh (show 0 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1) by positivity) W.z W.z' γ
  have hC0 : 0 ≤ C := hCa.trans hC
  refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hpac hq1 (by positivity) (by linarith)) (by positivity)) hf
    (Real.rpow_nonneg (le_trans zero_le_one (one_le_size_volume _ _ _ _)) _) ?_
  have : 0 ≤ lossP large₂.sc.b C D.R.m W.z W.z' γ p := by linarith
  positivity
end Formalism.MainNotions.BridgeLemma
