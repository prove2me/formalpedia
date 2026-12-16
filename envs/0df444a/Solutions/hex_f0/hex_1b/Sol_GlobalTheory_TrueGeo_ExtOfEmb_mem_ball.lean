-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ExtOfEmb.mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:11.685773+00:00
-- url     : https://prove2.me/submissions/f5f2a418-373f-4577-afc1-14b8a6c25949

import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ExtOfEmb
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K]
namespace GlobalTheory.TrueGeo.ExtOfEmb
theorem _root_.solution (ι : K →+* ℂ_[p]) (z : K) : z ∈ ball ι ↔ ‖ι z‖ ≤ 1 := Iff.rfl
end GlobalTheory.TrueGeo.ExtOfEmb
