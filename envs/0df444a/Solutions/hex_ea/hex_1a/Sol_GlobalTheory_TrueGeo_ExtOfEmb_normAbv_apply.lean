-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ExtOfEmb.normAbv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:24.660197+00:00
-- url     : https://prove2.me/submissions/d2754c5c-1c25-48e4-81de-ad4c65f515fc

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
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.ExtOfEmb
theorem _root_.solution (φ : F →+* ℂ_[p]) (x : F) : normAbv φ x = ‖φ x‖ := rfl
end GlobalTheory.TrueGeo.ExtOfEmb
