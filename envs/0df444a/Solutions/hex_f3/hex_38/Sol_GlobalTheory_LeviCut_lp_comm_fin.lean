-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_comm_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:54.283228+00:00
-- url     : https://prove2.me/submissions/326e5422-9261-49da-b697-b294dff1437d

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_a3.hex_ab.Thm_Formalism_CohomologicalDescent_LR_fock_der
import Theorems.hex_29.hex_7c.Thm_GlobalTheory_LeviCut_lpTen_lTensor
import Theorems.hex_1e.hex_61.Thm_GlobalTheory_LeviCut_lpTen_rTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem solution (hDer : ResDer) (p q : ℕ) (a b : Fin (p + q)) (hab : (a : ℕ) < p ↔ (b : ℕ) < p)
    (f g : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) :
    lpTen p q (resT ℚ p q (Formalism.CohomologicalDescent.LR.der (p + q) (p + q) b a f)) (resT ℚ p q g) =
      lpTen p q (resT ℚ p q f) (resT ℚ p q (Formalism.CohomologicalDescent.LR.der (p + q) (p + q) a b g)) := by
  induction a using Fin.addCases with
  | left a₁ =>
    induction b using Fin.addCases with
    | left b₁ =>
      rw [(hDer p q f).1 b₁ a₁, (hDer p q g).1 a₁ b₁]
      exact lpTen_rTensor p q _ _ (fun f g => Formalism.CohomologicalDescent.LR.fock_der b₁ a₁ f g) _ _
    | right b₂ =>
      exfalso
      have h1 : ((Fin.castAdd q a₁ : Fin (p + q)) : ℕ) < p := by simp
      have h2 : ¬ ((Fin.natAdd p b₂ : Fin (p + q)) : ℕ) < p := by simp
      exact h2 (hab.mp h1)
  | right a₂ =>
    induction b using Fin.addCases with
    | left b₁ =>
      exfalso
      have h1 : ¬ ((Fin.natAdd p a₂ : Fin (p + q)) : ℕ) < p := by simp
      have h2 : ((Fin.castAdd q b₁ : Fin (p + q)) : ℕ) < p := by simp
      exact h1 (hab.mpr h2)
    | right b₂ =>
      rw [(hDer p q f).2.1 b₂ a₂, (hDer p q g).2.1 a₂ b₂]
      exact lpTen_lTensor p q _ _ (fun f g => Formalism.CohomologicalDescent.LR.fock_der b₂ a₂ f g) _ _
