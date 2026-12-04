-- Prove2me | solution 1 for GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.star_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:42.480803+00:00
-- url     : https://prove2.me/submissions/e9000e54-d723-4a89-ad2c-1d7fd9c9d38a

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
namespace GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
theorem _root_.solution (D : D7) (x : D.host.E) : star x = D.host.conj x := by
  have := D.host.der.cm
  obtain ⟨ψ⟩ := (inferInstance : Nonempty (D.host.E →+* ℂ))
  have hc : ∀ y, ψ (D.host.conj y) = starRingEnd ℂ (ψ y) :=
    (D.host.der.conj_iff ψ D.host.conj).2 (MulEquiv.apply_symm_apply _ _)
  apply ψ.injective
  rw [hc]
  exact NumberField.IsCMField.complexEmbedding_complexConj _ ψ x
end GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
