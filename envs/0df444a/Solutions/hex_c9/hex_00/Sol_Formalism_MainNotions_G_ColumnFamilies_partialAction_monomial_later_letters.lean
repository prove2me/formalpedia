-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.partialAction_monomial_later_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:31.635488+00:00
-- url     : https://prove2.me/submissions/3e00f69b-f6d3-4a40-9bf4-366b2ddcb5f7

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {L : Type*} [CommRing L] (isVec : ℕ → Bool) (i : ℕ) (g gi : Matrix (Fin n) (Fin n) L)
    (β : ℕ × Fin n →₀ ℕ) (hβ : ∀ x : ℕ × Fin n, x.1 < i → β x = 0) :
    actI isVec i g gi (monomial β 1) = monomial β 1 := by
  unfold actI
  rw [aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun x hx => ?_
  have : ¬ x.1 < i := fun h => (Finsupp.mem_support_iff.1 hx) (hβ x h)
  rw [if_neg this]
end Formalism.MainNotions.G.ColumnFamilies
