-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypOf.gOf_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:24.643377+00:00
-- url     : https://prove2.me/submissions/fad15e78-e2a8-4e03-9bc7-9e716a9c4ff0

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Theorems.hex_78.hex_e5.Thm_Formalism_L2_SG_Pf_SzHypOf_gOf_place
import Theorems.hex_25.hex_f7.Thm_Formalism_L2_SG_Pf_SzHypOf_card_places
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8d.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_card_places
import Theorems.hex_f7.hex_e3.Thm_Formalism_MainNotions_BesselShellMomentBounds_card_places
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_43.hex_43.Thm_Formalism_MainNotions_BridgeLemma_log_b
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_69.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_one_le_f
import Theorems.hex_ae.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_lt_b
import Theorems.hex_3f.hex_87.Thm_Formalism_MainNotions_BridgeLemma_szaMass_pos
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypOf
variable (D : D7) (e : InfinitePlace D.host.E ≃ D.what₂.Tau)
variable {D e}
namespace Formalism.L2.SG.Pf.SzHypOf
theorem _root_.solution {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT : ℝ} (hD : StandingNumericalData D C0)
    (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (h40 : 40 ≤ Cl) : (Formalism.L2.SG.SpectralTiesReal.gOf D e).Hyp large₂.sc.b 5 3 := by
  have hHc := hH
  obtain ⟨-, -, a3, a4, -, -, -, -, -, -, -, a12, -, a14, -, a16, -, -, a19, a20, -, -, -, -, -⟩ := hHc
  have hk5 := Formalism.MainNotions.BridgeLemma.five_le_k D
  have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (show 1 ≤ D.R.k by omega)
  have hf1 := Formalism.MainNotions.BridgeLemma.one_le_f D
  have hL1 := Formalism.MainNotions.BridgeLemma.one_le_L large₂
  have hm := Formalism.MainNotions.BridgeLemma.m_eq D
  refine ⟨fun w => ?_, fun w => ?_, Formalism.MainNotions.BridgeLemma.one_lt_b large₂, ?_, ?_, a19, ?_, a12, a14, ?_, ?_,
    Formalism.MainNotions.BridgeLemma.szaMass_pos D _⟩
  · rw [gOf_place]; exact Formalism.MainNotions.BridgeLemma.cfg_ok hD hH (e w)
  · rw [gOf_place]; exact Formalism.MainNotions.BridgeLemma.cfg_small hH h40 (e w)
  · show 2 * D.R.rS + 2 ≤ Fintype.card _
    rw [card_places D e, ← hm]
    have h2 := D.R.two_le_m
    calc D.R.m ≤ D.R.m ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ D.R.f := a3
  · show Fintype.card _ ≤ D.R.k
    rw [card_places D e]; exact a4
  · show (2 * D.host.v) ^ D.R.f = (2 * D.host.v) ^ Fintype.card _
    rw [card_places D e]
  · intro w j hj1 hjm
    have hjm' : j ≤ D.R.m := by rw [hm]; exact hjm
    have h := (a16 (e w) j hj1 hjm').1
    show (D.R.k : ℝ) ^ (3 : ℝ) ≤ bOne D (e w) j
    calc (D.R.k : ℝ) ^ (3 : ℝ) ≤ (D.R.k : ℝ) ^ Cl := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      _ ≤ _ := le_trans (le_max_left _ _) h
  · show ((D.R.k : ℝ) * (Fintype.card (InfinitePlace D.host.E) : ℝ) * Real.log large₂.sc.b) ^ (5 : ℝ) ≤ D.s.Del
    rw [card_places D e, Formalism.MainNotions.BridgeLemma.log_b]
    have hx : (1 : ℝ) ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := by
      have := mul_le_mul hk1 hf1 zero_le_one (by linarith)
      nlinarith
    calc ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ (5 : ℝ) ≤ ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ Cl :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := a20
end Formalism.L2.SG.Pf.SzHypOf
