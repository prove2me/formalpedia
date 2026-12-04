-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBCovN.log_rd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:37:59.43471+00:00
-- url     : https://prove2.me/submissions/eb64ada8-3fc2-4019-99a0-35a2d73dca4a

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_79.hex_34.Thm_Formalism_MainNotions_S_two_le_scb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBCovN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LoopBCovN
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt large₂) :
    Real.log (2 * D.host.v) ≤ Real.log large₂.sc.b / 72 := by
  obtain ⟨-, -, -, -, hT, hC, hQ, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, hr1, hr2⟩ := hQ
  have h2v : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
  rw [h2v]
  have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_lt.le
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_lt.le
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have ht : (1 : ℝ) ≤ D.R.t := hT.1
  have hqd : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ (D.host.q : ℝ) * D.host.d := by
    have h1 : (1 : ℝ) ≤ (D.host.q : ℝ) * D.host.d := by nlinarith
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hcond : D.host.rdE ≤ Formalism.MainNotions.szCond large₂ := by
    unfold Formalism.MainNotions.szCond
    calc D.host.rdE ≤ (D.host.QS : ℝ) / 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) := hr2
      _ ≤ (D.host.QS : ℝ) / 2 * ((D.host.q : ℝ) * D.host.d) := by gcongr
      _ ≤ (D.host.QS : ℝ) * D.host.q * D.host.d := by
        have h0 : (0 : ℝ) ≤ (D.host.QS : ℝ) * ((D.host.q : ℝ) * D.host.d) := by positivity
        nlinarith
  have hc1 : (1 : ℝ) ≤ Formalism.MainNotions.szCond large₂ := le_trans hr1 hcond
  have hb0 : 0 < large₂.sc.b := lt_of_lt_of_le (by norm_num) (Formalism.MainNotions.S.two_le_scb large₂)
  have h36 : Formalism.MainNotions.szCond large₂ ^ 36 ≤ Real.sqrt large₂.sc.b := by
    have : Formalism.MainNotions.szCond large₂ ^ 36 ≤ Formalism.MainNotions.szCond large₂ ^ 36 * (D.R.t : ℝ) ^ 150 := by
      have : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ ht
      nlinarith [pow_pos (lt_of_lt_of_le one_pos hc1) 36]
    exact this.trans hC
  have hl := Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hc1) 36) h36
  rw [Real.log_pow, Real.log_sqrt hb0.le] at hl
  have hl2 := Real.log_le_log (lt_of_lt_of_le one_pos hr1) hcond
  push_cast at hl
  linarith
end Formalism.L2.SG.Pf.LoopBCovN
