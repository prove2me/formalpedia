-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_8
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-11T05:24:16.462939+00:00
-- url     : https://prove2.me/submissions/7eea65bf-4f06-4950-a3a1-55c08fd8f6b2

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_63.hex_8c.Thm_Kyprianou_Ch10_Bridges_originalBoundedSupremumScaleCounterexample

set_option autoImplicit false

/-- DISPROOF of the card `Kyprianou.Ch10.Draft.result_10_8`
(`e4d85d6b-ef64-4760-8525-ee1ee427bd2c`, TITLE "Corollary 10.8: The finite supremum
distribution and its criticality classification").

The card's proposition is
`Kyprianou.Ch10.StageD1Certificates.certCorollary10_8`
(defined at `local/Definitions/Def_Kyprianou_Ch10_Core04.lean:447-451`), the faithful
formalisation of Corollary 10.8.  Its negation is already Proved on the platform as the
donor card `Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample`
(`638c15b7-654b-5159-8545-afdd5268c555`), published as the module
`Theorems.Thm_Kyprianou_Ch10_Bridges_originalBoundedSupremumScaleCounterexample`
(mirror: `local/Theorems/Thm_Kyprianou_Ch10_Bridges_originalBoundedSupremumScaleCounterexample.lean:14`,
whose published statement is literally
`¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8`).

No new mathematics.  Alternative (equally valid) import:
`Theorems.Thm_Kyprianou_Ch10_Draft_result_10_8_refuted`, which exposes
`Kyprianou.Ch10.Draft.result_10_8_refuted` (used that way in the accepted proof of
`Kyprianou.Ch10.Draft.main_10_repaired_v10`, see
`out/round55/donors/main_10_repaired_v10.lean`). -/
theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by
  exact Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
