-- Prove2me | Theorems.hex_47.hex_72.Thm_GlobalTheory_CoordUnique_coords_unique_of_field
-- name    : GlobalTheory.CoordUnique.coords_unique_of_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:13:28.370517+00:00
-- url     : https://prove2.me/theorems/47726832-dba9-5aa2-bc9f-eefe5323de90
-- title:
--   Coord Unique: coords unique of field
-- statement:
--   The Coord Unique construction uses the coords unique of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionTensorRelativeBasisCoordsUnique.lean#L8-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionTensorRelativeBasisCoordsUnique.lean#L8-L49

import Mathlib
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_45.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionTensorRelativeBasisCoordsUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
open GlobalTheory GlobalTheory.CoordUnique

theorem GlobalTheory.CoordUnique.coords_unique_of_field {K E A : Type*} [Field K] [Ring E] [Nontrivial E] [Algebra K E] [AddCommGroup A]
    [Module K A] (w : E) (hw : ∀ f : K, algebraMap K E f ≠ w) (a b : A)
    (h : a ⊗ₜ[K] (1 : E) + b ⊗ₜ[K] w = 0) : a = 0 ∧ b = 0 := by sorry
