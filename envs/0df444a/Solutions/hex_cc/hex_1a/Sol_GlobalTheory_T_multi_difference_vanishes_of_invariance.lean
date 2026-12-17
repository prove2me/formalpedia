-- Prove2me | solution 1 for GlobalTheory.T.multi_difference_vanishes_of_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:21:01.871334+00:00
-- url     : https://prove2.me/submissions/65f7328e-e4d2-43f0-bfe1-7571dbdbe0f1

import Mathlib
import Definitions.hex_8a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvariance
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_48.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvarianceStatement
import Theorems.hex_bc.hex_fc.Thm_GlobalTheory_FinDiffPow_sum_multiDiff_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type 1) [AddCommGroup A] (f : A → ℤ) (d : ℕ), DiffVanish (d + 1) f → ∀ (N : ℕ) (g : Fin N → A) (p : ℕ), 2 ≤ p → (∀ (a : ℕ) (c : A), ∑ i, f (p ^ a • g i + c) = (N : ℤ) * f c) → ∀ (m D : ℕ) (S : Finset (Fin D)), S.Nonempty → ∀ P : Fin D → A, ∑ i, multiDiff (fun j => if j ∈ S then m • g i else P j) f 0 = 0 := by
  first | exact @GlobalTheory.FinDiffPow.sum_multiDiff_eq_zero | exact GlobalTheory.FinDiffPow.sum_multiDiff_eq_zero | (intros; apply GlobalTheory.FinDiffPow.sum_multiDiff_eq_zero <;> assumption)
end _root_.GlobalTheory.T
