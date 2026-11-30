-- Prove2me | solution 1 for GlobalTheory.MirTower.mirU_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:46.543402+00:00
-- url     : https://prove2.me/submissions/fb10adba-b42a-4736-abfd-7af95a3494f9

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {m n : ℕ} (h : m ≤ n) : mirU R a m ≤ mirU R a n := fun _ hg i k hi hk => hg i k (h.trans hi) hk
end GlobalTheory.MirTower
