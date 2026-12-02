-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.Per.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:26:00.653167+00:00
-- url     : https://prove2.me/submissions/ab8220a3-46c6-4709-8fa0-78a2e1215675

import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
theorem _root_.solution {L V : Type} [AddCommGroup L] {a N : ℕ} {φ : L → V} (h : Per a φ) (hd : a ∣ N) :
    Per N φ  := by
  intro x z
  obtain ⟨c, rfl⟩ := hd
  have := h x (c • z)
  first
    | (simpa [Nat.cast_mul, mul_smul] using this)
    | (rw [← this]; congr 2; simp [mul_smul, Nat.cast_mul])
    | (rw [← this]; simp [mul_smul, Nat.cast_mul, mul_comm])

