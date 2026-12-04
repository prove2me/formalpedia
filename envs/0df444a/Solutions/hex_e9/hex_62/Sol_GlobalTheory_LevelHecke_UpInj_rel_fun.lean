-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpInj.rel_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:57.997363+00:00
-- url     : https://prove2.me/submissions/1a59bc4b-c54b-4b23-95e9-c6680c755ff5

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSumsStatement
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_LevelHecke_UpInj_mem_of_one
import Theorems.hex_d9.hex_4d.Thm_GlobalTheory_LevelHecke_UpInj_f_sub
import Theorems.hex_c4.hex_b7.Thm_GlobalTheory_LevelHecke_UpInj_pi_sub
import Theorems.hex_27.hex_56.Thm_GlobalTheory_LevelHecke_UpInj_te_mem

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
theorem _root_.solution (ht : res t = 0) (hr : Red res t Λ π) {q : Pr R V k} {w w' : W}
    (h : Rel res t Λ π q w) (h' : Rel res t Λ π q w') : w = w' := by
  obtain ⟨ho, hk, e, he, rfl⟩ := h
  obtain ⟨-, -, e', he', rfl⟩ := h'
  have m := mem_of_one ho he
  have m' := mem_of_one ho he'
  have h1 : e - e' ∈ Λ := (hk _).2 ⟨sub_mem m m', by rw [f_sub ho m m', he, he', sub_self]⟩
  have h2 := hr.smul t _ h1
  rw [ht, zero_smul, smul_sub, pi_sub hr (te_mem ht ho hk m) (te_mem ht ho hk m')] at h2
  exact sub_eq_zero.1 h2
end GlobalTheory.LevelHecke.UpInj
