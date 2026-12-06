-- Prove2me | solution 1 for GlobalTheory.T.exists_normOne_mul_compact_of_twistedNorm_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:26:46.09204+00:00
-- url     : https://prove2.me/submissions/c2f73146-3d83-4307-84f1-3b98ca3b9faf

import Mathlib
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_bd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompactStatement
import Theorems.hex_16.hex_c2.Thm_GlobalTheory_Tw_NormOneCore_exists_normOne_mul_compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [NontriviallyNormedField K] [ProperSpace K] [StarRing K], (∀ x : K, ‖star x‖ = ‖x‖) → ∀ (n : ℕ) (δ : Matrix (Fin n) (Fin n) K), GlobalTheory.Tw.Reg δ → ∀ C : Set (GL (Fin n) K), IsCompact C → ∃ D : Set (GL (Fin n) K), IsCompact D ∧ ∀ z : GL (Fin n) K, (z : Matrix (Fin n) (Fin n) K) ∈ Algebra.adjoin K {GlobalTheory.Tw.nrm δ} → ∀ u ∈ C, (u : Matrix (Fin n) (Fin n) K) = (z : Matrix (Fin n) (Fin n) K) * GlobalTheory.Tw.adj δ (z : Matrix (Fin n) (Fin n) K) → ∃ t : GL (Fin n) K, (t : Matrix (Fin n) (Fin n) K) ∈ Algebra.adjoin K {GlobalTheory.Tw.nrm δ} ∧ (t : Matrix (Fin n) (Fin n) K) * GlobalTheory.Tw.adj δ (t : Matrix (Fin n) (Fin n) K) = 1 ∧ ∃ d ∈ D, z = t * d := by
  first | exact @GlobalTheory.Tw.NormOneCore.exists_normOne_mul_compact | exact GlobalTheory.Tw.NormOneCore.exists_normOne_mul_compact | (intros; apply GlobalTheory.Tw.NormOneCore.exists_normOne_mul_compact <;> assumption)
