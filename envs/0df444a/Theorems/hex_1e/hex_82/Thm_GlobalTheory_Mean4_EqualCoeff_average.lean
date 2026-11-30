-- Prove2me | Theorems.hex_1e.hex_82.Thm_GlobalTheory_Mean4_EqualCoeff_average
-- name    : GlobalTheory.Mean4.EqualCoeff.average
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:43:19.479918+00:00
-- url     : https://prove2.me/theorems/1e824c03-8f3d-5082-9ea1-5f839962f363
-- title:
--   Equal Coeff: average
-- statement:
--   The Equal Coeff construction uses the average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeChangeOfRelabelling.lean#L50-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeChangeOfRelabelling.lean#L50-L99

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.Mean4.EqualCoeff.average (j d : ℕ) (G : Subgroup (Equiv.Perm ι)) [MulAction.IsPretransitive G ι]
    (φ hh : Pol ι N →ₗ[ℝ] ℝ) (v k e : ℝ)
    (hφ : ∀ σ ∈ G, ∀ F : Pol ι N, F.IsHomogeneous d → φ (rename (Prod.map σ id) F) = φ F)
    (hhh : ∀ σ ∈ G, ∀ F : Pol ι N, F.IsHomogeneous d → hh (rename (Prod.map σ id) F) = hh F)
    (al be : ι → ℝ) (E : Pol ι N) (hE : E.IsHomogeneous d) (hc : CoefLe E e)
    (h : ∀ u : ι → Fin N → ℝ, φ (linRoot u ^ d) =
      v * (hh (linRoot u ^ d) + k * flagDeg ι N u * ev u (invForm j al be)) + ev u E) :
    ∃ (a b : ℝ) (E' : Pol ι N), E'.IsHomogeneous d ∧ CoefLe E' e ∧ ∀ u : ι → Fin N → ℝ, φ (linRoot u ^ d) =
      v * (hh (linRoot u ^ d) + k * flagDeg ι N u * ev u (invForm j (fun _ => a) (fun _ => b))) + ev u E' := by sorry
