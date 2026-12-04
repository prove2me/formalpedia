-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:24.827456+00:00
-- url     : https://prove2.me/submissions/f6c1bb39-466f-4f60-ae7c-20ca64a37a0b

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_6a.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_Dstar_pos
import Theorems.hex_c3.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_d_GamP_eq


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C' Cl Cg cb Cw cT CT C0 A : ℝ}
    (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cw cT CT C0 A) :
    1 ≤ C0 ∧ 1 ≤ C0 * Formalism.MainNotions.BridgeLemma.rDD D u' * GamS D large₂ ^ 2 := by
  unfold Cnt.Hyp Cnt.Hyp0 at hH
  obtain ⟨⟨-, hD, hC0⟩, -⟩ := hH
  refine ⟨hC0, ?_⟩
  unfold StandingNumericalData at hD
  have hw := (hD.2.2.2.2.2.2.2.2.2.1 u').1
  rw [Formalism.MainNotions.BridgeLemma.d_GamP_eq (D := D) (large₂ := large₂) u'] at hw
  have hDs : 0 < D.what₂.Dstar := Formalism.MainNotions.BridgeLemma.Dstar_pos D
  have hG : 0 < GamS D large₂ := Real.exp_pos _
  have hC0p : 0 < C0 := by linarith
  rw [zpow_neg, zpow_ofNat, div_le_iff₀ hC0p] at hw
  unfold Formalism.MainNotions.BridgeLemma.rDD
  rw [show C0 * ((D.duS u' : ℝ) / D.what₂.Dstar) * GamS D large₂ ^ 2 =
      ((D.duS u' : ℝ) * C0 * GamS D large₂ ^ 2) / D.what₂.Dstar by ring, le_div_iff₀ hDs, one_mul]
  have h2 : D.what₂.Dstar = (GamS D large₂ ^ 2)⁻¹ * D.what₂.Dstar * GamS D large₂ ^ 2 := by field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
end Formalism.L2.SG.LoopTieOf
