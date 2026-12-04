-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Places.level_prime_division_of_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:31.927031+00:00
-- url     : https://prove2.me/submissions/c6397caa-4708-4820-a60c-f3827b7b36cb

import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_d4.hex_ad.Thm_Formalism_MainNotions_J_family_levelPrime_summary_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Places
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.Places
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (crystallineComparison : ℝ) (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (tSet : SettingEventually Fm) (hTu : TuSize Fm) :
    LocalQuadraticParts.LevelTFamily Fm := by
  obtain ⟨x0, h0⟩ := h10
  obtain ⟨x1, h1⟩ := tSet
  refine J.family_levelPrime_summary_closed Fm crystallineComparison hTu (dlSize eps Fm) ⟨max (max x0 x1) (Fm.x1 + 1), fun x hx i => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : Fm.x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  exact ⟨fun u => (h0 x hx0 i u (h1 x hx1 hx2 i u)).2.1, fun u => (h0 x hx0 i u (h1 x hx1 hx2 i u)).2.2.2.2.1⟩
end Formalism.L2.GlobalTheoryTheory.Places
