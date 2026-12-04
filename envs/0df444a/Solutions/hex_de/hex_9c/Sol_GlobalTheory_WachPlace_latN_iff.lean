-- Prove2me | solution 1 for GlobalTheory.WachPlace.latN_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:02.325878+00:00
-- url     : https://prove2.me/submissions/4d8bc490-3866-4499-b19c-3405da42c666

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne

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
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
namespace GlobalTheory.WachPlace
theorem _root_.solution {ι : Type} {n : ℕ} {O L : Type} [CommRing O] [Field L] (l : ℕ) [Fact l.Prime]
    [Algebra ℤ_[l] O] (N : Lat ι n O) (h : ℕ) (u : ℤ_[l]ˣ) (U' : ι → Fin n → ℤ) (em : O →+* L)
    (jj : ℕ → O⟦X⟧ →+* L⟦X⟧) :
    LatN l N h u U' em jj ↔ ∀ i, LatAt l (N.P i) (N.D i) (N.Th i) h u (U' i) em jj := by
  unfold LatN LatAt
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    exact ⟨h1 i, h2 i, h3 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩
end GlobalTheory.WachPlace
