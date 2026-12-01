-- Prove2me | solution 1 for PPADSIS.SubexpSIS.lemma_3_9_sized
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-11-30T19:29:21.065452+00:00
-- url     : https://prove2.me/submissions/0b51b08c-67f3-45cf-8c75-b5271223fa94

import Theorems.hex_93.hex_e5.Thm_PPADSIS_SubexpSIS_searchRTC_spec
import Theorems.hex_df.hex_4c.Thm_PPADSIS_SubexpSIS_searchRTC_polyTime_sized
open PPADSIS.SubexpSIS

theorem solution :
    ∃ Φ : Circuit → RTC,
      PPSLattice.PolyTimeOn (fun φ : Circuit => unary φ.nIn ++ false :: φ.enc)
        (fun φ => (Φ φ).enc) ∧
      ∃ k : ℕ, ∀ φ : Circuit, φ.WF → φ.outs.length = 1 →
        (Φ φ).WF ∧ (Φ φ).p = φ.nIn ∧ (Φ φ).size ≤ (φ.size + 2) ^ k ∧
        (Φ φ).output = searchOutput φ.nIn (fun a => φ.eval a = [true]) :=
  ⟨searchRTC, searchRTC_polyTime_sized, searchRTC_spec⟩

