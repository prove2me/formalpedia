-- Prove2me | solution 1 for GlobalTheory.LogBasis.mem_span_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:32:38.116485+00:00
-- url     : https://prove2.me/submissions/68e22ad4-c4e5-4077-9ec0-72e2417c47e6

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequenceExtendCoords
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogBasis
theorem _root_.solution {R : Type} [CommRing R] (d : Derivation ℤ R R) {p : R} (h : p ∣ d p) :
    ∀ r ∈ Ideal.span {p}, d r ∈ Ideal.span {p} := by
  intro r hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  obtain ⟨e, he⟩ := h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, he]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨e, mul_comm e p⟩))
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p))
