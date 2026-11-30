-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.gram_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:10.154423+00:00
-- url     : https://prove2.me/submissions/354cd857-1033-4163-b315-9d0e558584bd

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Polynomial
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (e : Fin D.n → D.La) :
    ((D.gram e).map (IsCMField.complexConj D.F : D.F →+* D.F))ᵀ = D.gram e := by
  ext i j
  simp [Datum.gram, D.conj_hermF]
end Datum
end GlobalTheory.UPel.HT
