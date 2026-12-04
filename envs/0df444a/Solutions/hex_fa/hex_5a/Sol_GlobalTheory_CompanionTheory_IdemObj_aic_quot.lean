-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.aic_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:06.24584+00:00
-- url     : https://prove2.me/submissions/2bb8b1b4-c613-4378-9486-c5a61afbe460

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {R : Type} [CommRing R] {e : R}
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution (h : ∀ P : Polynomial R, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x)
    (P : Polynomial (Q e)) (hm : P.Monic) (hd : 0 < P.natDegree) : ∃ x, P.IsRoot x := by
  have : Nontrivial (Q e) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    rw [Subsingleton.elim P 0, Polynomial.natDegree_zero] at hd
    exact lt_irrefl _ hd
  have hl : P ∈ Polynomial.lifts (Ideal.Quotient.mk (Ideal.span {1 - e})) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => Ideal.Quotient.mk_surjective _
  obtain ⟨q, rfl, hq, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  have hn : q.natDegree = (q.map (Ideal.Quotient.mk (Ideal.span {1 - e}))).natDegree :=
    Polynomial.natDegree_eq_of_degree_eq hq
  obtain ⟨x, hx⟩ := h q hqm (hn ▸ hd)
  have hx' : q.eval x = 0 := hx
  exact ⟨Ideal.Quotient.mk _ x, by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_apply, hx', map_zero]⟩
end GlobalTheory.CompanionTheory.IdemObj
