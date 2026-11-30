-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.lin_ptPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:07:32.091394+00:00
-- url     : https://prove2.me/submissions/8d9e8bfe-8e17-4b0d-97f5-44efbc3a523d

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_9b.hex_24.Thm_PositivityTheory_HtPt_Ca_coeff_subst_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (φ : Pt R 1 d) {p : ℕ} (hp : 1 ≤ p) : lin (comp1 φ (ptPow R d p 0)) p = lin φ 1 := by
  ext i j
  have hx : (fun q : Fin 1 × Fin d => (![ptPow R d p 0] : Fin 1 → Pt R 1 d) q.1 q.2) =
      fun q => (X q : MvPowerSeries (Fin 1 × Fin d) R) ^ (fun _ => p) q := by
    funext q
    obtain ⟨q1, q2⟩ := q
    fin_cases q1
    rfl
  show coeff (Finsupp.single ((0 : Fin 1), j) p)
      (subst (fun q : Fin 1 × Fin d => (![ptPow R d p 0] : Fin 1 → Pt R 1 d) q.1 q.2) (φ i)) =
    coeff (Finsupp.single ((0 : Fin 1), j) 1) (φ i)
  rw [hx, coeff_subst_pow (fun _ => p) (fun _ => hp) (φ i) (Finsupp.single (0, j) 1) _ ?_]
  intro t
  simp only [Finsupp.single_apply]
  split_ifs <;> simp
end PositivityTheory.HtPt.Ca
