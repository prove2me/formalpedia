-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of_shortAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:17:38.763814+00:00
-- url     : https://prove2.me/submissions/059217f0-2d54-4f84-890e-e827cc8d0527

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Theorems.hex_b1.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_keyBound_mono
import Theorems.hex_c3.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_one_le_radius_sq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_14.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_keyBound_of
import Theorems.hex_61.hex_6a.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (hC : 3 ≤ C₀) (S : HSpace D.host.E) (q n : ℕ)
    (hn : 1 ≤ n) (hr : S.rank = n) (h : ShortAt D u C₀ S q n) : KeyBound S q (msLat D u C₀ n) := by
  obtain ⟨hS, hCS, hCC⟩ := h
  have h1 := one_le_radius_sq D u C₀ (by linarith) n hn
  have hρ : 0 ≤ msRho D u C₀ n := by
    unfold msRho
    linarith
  have hB2 : 0 ≤ coordinateLogBound D u C₀ n := by
    unfold coordinateLogBound
    have := Real.log_nonneg h1
    positivity
  refine keyBound_mono S q (keyBound_of S q _ _ hρ hB2 hS hCS hCC) ?_
  rw [hr, Formalism.MainNotions.flipTwoThree.b_finrank_host]
  have hle : Real.log (2 * msRho D u C₀ n + 1) ≤ Real.log (C₀ * radiusSq D u C₀ n) := by
    unfold msRho
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((2 * D.R.f : ℕ) : ℝ) := by positivity
  have key := mul_le_mul_of_nonneg_left hle hn2
  unfold msLat coordinateLogBound
  unfold radiusSq at key ⊢
  push_cast at key ⊢
  linarith [key]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
