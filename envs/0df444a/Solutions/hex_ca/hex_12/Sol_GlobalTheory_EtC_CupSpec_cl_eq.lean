-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.cl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:00.493902+00:00
-- url     : https://prove2.me/submissions/0198256f-b3ae-4fbf-b238-b43d0d0a336d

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
theorem _root_.solution {N : ℕ} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) : cl x j l = x.sub j l h := dif_pos h
end GlobalTheory.EtC.CupSpec
