-- Prove2me | solution 1 for GlobalTheory.CongW.PlaceEmb.mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:33.979139+00:00
-- url     : https://prove2.me/submissions/76c2d5a9-adce-44ad-859c-d1a7b23a2848

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CongW.PlaceEmb
theorem _root_.solution (σ : K →+* PadicAlgCl p) (y : 𝓞 K) : y ∈ smallIdeal σ ↔ ‖σ (y : K)‖ < 1 := Iff.rfl
end GlobalTheory.CongW.PlaceEmb
