-- Prove2me | solution 1 for Formalism.MainNotions.Ext.beW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:56.929419+00:00
-- url     : https://prove2.me/submissions/f8101f4e-b87c-4c0d-b5a0-655710684a5c

import Definitions.hex_95.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AddPtW
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Definitions.hex_87.hex_35.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ReadWHolds
import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Theorems.hex_08.hex_e5.Thm_Formalism_MainNotions_Ext_ptW_X
import Theorems.hex_4e.hex_7c.Thm_Formalism_MainNotions_Ext_coefWf_add
import Theorems.hex_5f.hex_ce.Thm_Formalism_MainNotions_Ext_coefWf_be
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_Ext_simeqW_of
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HA : AddPtW) (HM : MulPtW) (D : D7)
    (hs : ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (α : ℂ_[p] × ℂ_[p]), α ∈ OKp D lam → α.swap ∈ OKp D lam) :
    StatementBilinearWitt D := by
  intro hph _ hadd hend hbi hconj p _ cc δ g hAt hp5 hI hM
  have hOk : g.Ok := hAt.2.2.2.2
  have hF : IntegralW (g.add (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) := (hadd p cc δ g hAt).2 hM
  have hg : CoefWf g.ph := hph p cc δ g hAt hp5 hI hM
  have P : ∀ {σ : Type} (i : σ), PtW (Xv i : MvPowerSeries σ ℂ_[p]) := fun i => ptW_X i
  have B : ∀ {σ : Type} {a b : MvPowerSeries σ ℂ_[p]}, PtW a → PtW b → CoefWf (g.be a b) :=
    fun ha hb => coefWf_be HA g hOk hF hg ha hb
  have S : ∀ {σ : Type} {a b : MvPowerSeries σ ℂ_[p]}, PtW a → PtW b → PtW (g.add a b) :=
    fun {σ} {a} {b} ha hb => HA p g hOk hF σ a b ha hb
  refine ⟨B (P (0 : Fin 2)) (P (1 : Fin 2)), ?_, ?_, ?_⟩
  · exact simeqW_of (B (S (P (0 : Fin 3)) (P (1 : Fin 3))) (P (2 : Fin 3)))
      (coefWf_add (B (P (0 : Fin 3)) (P (2 : Fin 3))) (B (P (1 : Fin 3)) (P (2 : Fin 3))))
      (hbi p cc δ g hAt).1
  · exact simeqW_of (B (P (0 : Fin 3)) (S (P (1 : Fin 3)) (P (2 : Fin 3))))
      (coefWf_add (B (P (0 : Fin 3)) (P (1 : Fin 3))) (B (P (0 : Fin 3)) (P (2 : Fin 3))))
      (hbi p cc δ g hAt).2
  · intro α hα
    have h1 : PtW (g.mulBy α.1 (Xv 0) : MvPowerSeries (Fin 2) ℂ_[p]) :=
      HM p g hOk α.1 (hend p cc δ g hAt hp5 hI hM α hα) (Fin 2) _ (P 0)
    have h2 : PtW (g.mulBy α.2 (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) :=
      HM p g hOk α.2 (hend p cc δ g hAt hp5 hI hM α.swap (hs p g.lam α hα)) (Fin 2) _ (P 1)
    exact simeqW_of (B h1 (P (1 : Fin 2))) (B (P (0 : Fin 2)) h2) (hconj p cc δ g hAt (by omega) α hα)
end Formalism.MainNotions.Ext
