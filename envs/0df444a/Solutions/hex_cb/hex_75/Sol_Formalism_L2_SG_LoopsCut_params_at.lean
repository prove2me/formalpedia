-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.params_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:13.88232+00:00
-- url     : https://prove2.me/submissions/1279553b-bb2d-4d0c-a134-5526f39cd118

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_3d.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_d_log_b
import Theorems.hex_0c.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_d_m_eq
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_d_one_le_L
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_76.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_parameters_of_hypotheses
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 C K₀ : ℝ}
    (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (X : HidaSetting D) (u : D.what₂.Word) (hCl : 4 ≤ Cl) (hCT : CT ≤ C)
    (hC : 1 ≤ C) (hK : K₀ ≤ C') :
    Formalism.HermitianLatticeCounting.LatticeSumBounds.Params C K₀ D.R.k (2 * D.R.rS + 2) D.R.f large₂.sc.b (X.B.g : ℝ) D.host.v (NT D u) (gamCap D large₂ C) := by
  obtain ⟨_, h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h23, h24, _⟩ := h.1
  have h2' : C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k := h2
  have h23' : Formalism.MainNotions.S.Tr D u ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (h23 u).2
  have h24' : Cl ≤ (D.R.m : ℝ) := h24
  have hm : 4 ≤ D.R.m := by
    have : (4 : ℝ) ≤ D.R.m := by linarith
    exact_mod_cast this
  have hL := Formalism.MainNotions.BridgeLemma.d_one_le_L D large₂
  have hM : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by positivity
  have hK' : K₀ * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k := by
    have := mul_le_mul_of_nonneg_right hK hM
    nlinarith
  have P := Formalism.MainNotions.BridgeLemma.parameters_of_hypotheses D large₂ h u hm (by linarith) (le_max_of_le_left hCT : CT ≤ max C large₂.CGam)
    (le_max_right _ _) hK'
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, _, _, _⟩ := P
  have hg : (X.B.g : ℝ) = gg D := by rw [X.g_eq]; unfold gg; push_cast; ring
  have hb := Formalism.MainNotions.BridgeLemma.d_two_le_b D large₂
  have hb1 : (1 : ℝ) ≤ large₂.sc.b := by linarith
  rw [← Formalism.MainNotions.BridgeLemma.d_m_eq D, hg]
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, ?_, ?_, ?_⟩
  · unfold NT
    have h1 : ((D.mem u).A.T : ℝ) ≤ large₂.sc.b ^ (C * (D.R.m : ℝ)) :=
      h23'.trans (Real.rpow_le_rpow_of_exponent_le hb1 (by gcongr))
    calc ((D.mem u).A.T : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ (C * (D.R.m : ℝ))) ^ D.R.f := by
          have : (0 : ℝ) ≤ ((D.mem u).A.T : ℝ) := Nat.cast_nonneg _
          gcongr
      _ = large₂.sc.b ^ (C * (D.R.m : ℝ) * D.R.f) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  · unfold gamCap
    have := large₂.CGam_pos
    have h0 : 0 ≤ min large₂.CGam C := le_min this.le (by linarith)
    exact Real.one_le_exp (by positivity)
  · unfold gamCap
    rw [Formalism.MainNotions.BridgeLemma.d_log_b]
    exact Real.exp_le_exp.2 (by
      have := min_le_right large₂.CGam C
      have h5 : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := hM
      nlinarith)
end Formalism.L2.SG.LoopsCut
