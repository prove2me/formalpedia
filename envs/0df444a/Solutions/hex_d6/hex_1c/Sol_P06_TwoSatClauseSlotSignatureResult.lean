-- Prove2me | solution 1 for P06_TwoSatClauseSlotSignatureResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:21:13.739782+00:00
-- url     : https://prove2.me/submissions/9fbbc29a-5d0a-4a06-8735-2d1ffec16a38

import Definitions.hex_6c.hex_04.Def_TwoSatSourceSignature

noncomputable section

/-- Unsatisfiable finite 2-CNF admits opposite implication paths and a
source-slot signature that evaluates to the two-boundary identity `1`. -/
theorem solution : TwoSatSourceSignature := by
  intro n F hwidth hne hunsat
  obtain ⟨v, hp, hq⟩ :=
    TwoSatImplicationPaths.unsat_implies_contradictorySCC F hwidth hne hunsat
  exact ⟨v, hp, hq,
    TwoSatImplicationPaths.twoBoundary_sourceSignature v hp hq⟩

theorem contract : TwoSatSourceSignature := _root_.solution

#check _root_.solution
#print axioms _root_.solution
#print axioms contract

end
