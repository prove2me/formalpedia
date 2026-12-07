-- Prove2me | solution 2 for UpperTheory.V.B4.mem_Zl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:26.963514+00:00
-- url     : https://prove2.me/submissions/b06dfac4-44ec-435d-9ccd-fd9e0afdf9d1

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.B4
open UpperTheory.V.Bern
theorem solution {l : ℕ} [Fact l.Prime] {x : ℚ} : x ∈ Zl l ↔ ¬ l ∣ x.den := by 
  exact Iff.rfl
