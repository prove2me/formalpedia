-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpInj.f_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:19:21.32549+00:00
-- url     : https://prove2.me/submissions/fd794599-2252-4fe9-8eb8-1134f91d206e

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSumsStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpInj
variable {R V k W : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W]
  {res : R →+* k} {t : R} {Λ : Submodule R V} {π : V → W}
namespace GlobalTheory.LevelHecke.UpInj
theorem _root_.solution {q : Pr R V k} (h : q.Ok res) {x y : V} (hx : x ∈ q.L) (hy : y ∈ q.L) :
    q.f (x - y) = q.f x - q.f y := by
  have := h.add (x - y) (sub_mem hx hy) y hy
  rw [sub_add_cancel] at this
  rw [this]; ring
end GlobalTheory.LevelHecke.UpInj
