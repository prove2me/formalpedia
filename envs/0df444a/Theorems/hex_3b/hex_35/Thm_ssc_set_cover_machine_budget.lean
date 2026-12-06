-- Prove2me | Theorems.hex_3b.hex_35.Thm_ssc_set_cover_machine_budget
-- name    : ssc_set_cover_machine_budget
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:48.73471+00:00
-- url     : https://prove2.me/theorems/3b354001-8d89-55d7-817d-afc607681a07
-- title:
--   The complete one-tape Set Cover algorithm
-- statement:
--   One deterministic four-symbol machine reads the original incidence table, returns the optimum on every input, and satisfies explicit bounds in terms of the stream length and contraction charges.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_67.hex_ed.Def_SscCoverExternal
import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
import Definitions.hex_0b.hex_e0.Def_SscCoverVisit
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.CoverParameters Ssc.CoverExternal

theorem ssc_set_cover_machine_budget :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀{n m k R : ℕ} (sets : Fin m→Finset (Fin n)),
      (∀i,(sets i).card≤k) → 0<R →
      (∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),
        2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
          (CoverMinimum.cursor n (groups n) j)).s⌉₊≤R) →
      let w := encodeCover k sets
      let g := (d n m k)^(ell n)
      ∃t,HaltsUsing M w (coverAnswer sets) t ((w.length+2)^p) ∧
        t≤(w.length+2)^p*(g^2*2^(k*ell n)+g*(2^CoverGuess.width n (groups n)*R)) := by sorry
