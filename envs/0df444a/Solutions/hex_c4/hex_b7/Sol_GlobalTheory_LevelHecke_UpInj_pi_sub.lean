-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpInj.pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:21:46.023861+00:00
-- url     : https://prove2.me/submissions/13cae094-ca7a-417a-8c8a-59fcd23f28fc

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
theorem _root_.solution (h : Red res t Λ π) {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) : π (x - y) = π x - π y := by
  have := h.add (x - y) (sub_mem hx hy) y hy
  rw [sub_add_cancel] at this
  rw [this]; abel
end GlobalTheory.LevelHecke.UpInj
