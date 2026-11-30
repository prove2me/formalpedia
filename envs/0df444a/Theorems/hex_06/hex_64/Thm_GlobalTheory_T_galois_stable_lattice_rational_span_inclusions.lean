-- Prove2me | Theorems.hex_06.hex_64.Thm_GlobalTheory_T_galois_stable_lattice_rational_span_inclusions
-- name    : GlobalTheory.T.galois_stable_lattice_rational_span_inclusions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:24:47.506336+00:00
-- url     : https://prove2.me/theorems/066471a8-153a-5f0d-9be0-2f4b01242cc5
-- title:
--   T: galois stable lattice rational span inclusions
-- statement:
--   The T construction uses the galois stable lattice rational span inclusions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisStableLatticeRationalSpanInclusionsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisStableLatticeRationalSpanInclusionsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticeRationalSpanInclusions
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_fe.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticeRationalSpanInclusionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_stable_lattice_rational_span_inclusions : ∀ (K K' L : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L] [NumberField L] [Algebra K K'] [IsGalois K K'] [Algebra K' L] (n : ℕ) (M : Submodule (𝓞 K') (Fin n → K')), (∀ (s : K' ≃ₐ[K] K'), ∀ x ∈ M, (fun i => s (x i)) ∈ M) → Submodule.span (𝓞 L) ((fun (x : Fin n → K) i => algebraMap K' L (algebraMap K K' (x i))) '' {x | (fun i => algebraMap K K' (x i)) ∈ M}) ≤ Submodule.span (𝓞 L) ((fun x i => algebraMap K' L (x i)) '' (M : Set (Fin n → K'))) ∧ (differentIdeal ℤ (𝓞 K')).map (algebraMap (𝓞 K') (𝓞 L)) • Submodule.span (𝓞 L) ((fun x i => algebraMap K' L (x i)) '' (M : Set (Fin n → K'))) ≤ Submodule.span (𝓞 L) ((fun (x : Fin n → K) i => algebraMap K' L (algebraMap K K' (x i))) '' {x | (fun i => algebraMap K K' (x i)) ∈ M}) := by sorry
