-- Prove2me | solution 1 for GlobalTheory.T.flag_adjacent_chart_fifth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:42:10.897152+00:00
-- url     : https://prove2.me/submissions/40ac981c-7f85-420f-9777-a142b598e8bb

import Mathlib
import Definitions.hex_8d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFifth
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_37.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFifthStatement
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_1c.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_main
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_main
import Theorems.hex_24.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FlagPt_main
import Theorems.hex_79.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_Pt_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_30.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_LowRead_main
import Theorems.hex_47.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Onto_main
import Theorems.hex_69.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Transv_main
import Theorems.hex_61.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_TwRead_main
import Theorems.hex_c9.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_main
import Theorems.hex_30.hex_cc.Thm_UpperTheory_Reformulated_B_MinorDeterminants_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N) (F : FrameData ι Ψ N M.Ω M.blk) (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X) (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)), IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h → ∀ z ∈ wO M Rb τ a k₀ ca cb F kb V r h, wRho M Rb τ k₀ ca cb F kb r h ε z ∈ wD ε V ∧ SameOrbit (wPhi M F bl h ε k₀ τ ca cb (wRho M Rb τ k₀ ca cb F kb r h ε z)) z := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WMan.Onto.main | exact GlobalTheory.CompanionTheory.Ar.PB.WMan.Onto.main | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WMan.Onto.main <;> assumption)
end _root_.GlobalTheory.T
