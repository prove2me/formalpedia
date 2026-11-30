-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardWord_mem_isotypicSumInitialLetters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:10.260497+00:00
-- url     : https://prove2.me/submissions/6588ee0e-82c8-48e4-b0e5-c46b7496a0e0

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_ef.hex_9c.Thm_Formalism_MainNotions_G_ColumnFamilies_lower_set_types_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
include D
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hpi : DomLowerSet pi) {b : Fin N → ℕ} (P : PPath m N LL b) (I : ℤ → Finset (Fin m))
    (hI : IsSt P.mu I) (hp : P.mu i ∈ pi) : Psi F P.mu I ∈ isotypicSumInitialLetters F LL i pi := by
  have h := lower_set_types_span D F N m LL b i pi hpi
  have h1 : Psi F P.mu I ∈ Submodule.span F {H | ∃ P : PPath m N LL b, ∃ I : ℤ → Finset (Fin m),
      IsSt P.mu I ∧ P.mu i ∈ pi ∧ H = Psi F P.mu I} := Submodule.subset_span ⟨P, I, hI, hp, rfl⟩
  rw [← h] at h1
  exact h1.2
end Formalism.MainNotions.G.ColumnFamilies
