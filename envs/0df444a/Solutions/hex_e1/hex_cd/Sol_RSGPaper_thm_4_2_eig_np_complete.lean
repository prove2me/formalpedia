-- Prove2me | solution 1 for RSGPaper.thm_4_2_eig_np_complete
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T02:45:42.058017+00:00
-- url     : https://prove2.me/submissions/705daa73-f918-4abf-bd0a-f96151503032

import Theorems.hex_1c.hex_d8.Thm_RSGPaper_eig_compiler_correct
import Theorems.hex_7f.hex_cb.Thm_RSGPaper_eig_compiler_polytime
import Theorems.hex_eb.hex_ab.Thm_RSGPaper_prop_3_3_recognition_in_np
import Theorems.hex_fa.hex_00.Thm_RSGRecognition_three_sat_hard
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

open RSGRecognition RSGPaper

theorem solution :
    InNP eigLanguage ∧
      NPHardOn (fun w => ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
          w = graphWord G adj ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
            NoNontrivialModule G ∧
            ∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)
        eigLanguage := by
  refine ⟨RSGPaper.prop_3_3_recognition_in_np.2.1, ?_⟩
  intro language inNP
  obtain ⟨g, ⟨gTime⟩, gCorrect⟩ := three_sat_hard language inNP
  obtain ⟨rTime⟩ := RSGPaper.eig_compiler_polytime
  exact ⟨EIGRuntime.reduce ∘ g, Turing.TM2ComputableInPolyTime.comp_of_polytime gTime rTime,
    fun w => (RSGPaper.eig_compiler_correct (g w)).1,
    fun w => (gCorrect w).trans (RSGPaper.eig_compiler_correct (g w)).2⟩
