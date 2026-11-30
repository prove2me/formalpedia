-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.sub_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:30.648836+00:00
-- url     : https://prove2.me/submissions/19680b5f-431b-408e-9a70-4d6c18565441

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {N j l : ℕ} (h : j + l ≤ N) (v : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l h).toOrderHom v : Fin (N + 1)) : ℕ) = v + j := rfl
end GlobalTheory.EtC.CupSpec
