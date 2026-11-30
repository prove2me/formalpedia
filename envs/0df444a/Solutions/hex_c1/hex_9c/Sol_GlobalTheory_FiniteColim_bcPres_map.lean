-- Prove2me | solution 1 for GlobalTheory.FiniteColim.bcPres_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:32.610817+00:00
-- url     : https://prove2.me/submissions/19bcf493-54c2-4f0a-8864-1b80be6c3b52

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
namespace GlobalTheory.FiniteColim
theorem _root_.solution {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A) (P : MvPolynomial (Fin n) R) :
    bcPres (S := S) φ (MvPolynomial.map (algebraMap R S) P) = (1 : S) ⊗ₜ[R] φ P := by
  unfold bcPres
  rw [MvPolynomial.aeval_map_algebraMap]
  have h : (aeval (R := R) (fun i => (1 : S) ⊗ₜ[R] φ (X i))) =
      (Algebra.TensorProduct.includeRight (R := R) (A := S)).comp φ :=
    MvPolynomial.algHom_ext (fun i => by simp)
  rw [h]
  rfl
end GlobalTheory.FiniteColim
