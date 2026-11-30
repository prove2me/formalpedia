-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.term_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:50:02.670839+00:00
-- url     : https://prove2.me/submissions/a3b3ec72-ccab-4877-bc89-f4553beb718c

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
import Theorems.hex_0e.hex_8b.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_eval_smul_homog
import Theorems.hex_01.hex_dd.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_nd_smul
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {G : MvPolynomial (Σ k, J k) ℂ} {a : K → ℕ} (hG : IsMultiHomog G a) {c : K → ℂ}
    (hc : ∀ k, c k ≠ 0) (z : (Σ k, J k) → ℂ) :
    ‖eval (fun p => c p.1 * z p) G‖ ^ 2 / nd a (fun p => c p.1 * z p) = ‖eval z G‖ ^ 2 / nd a z := by
  rw [eval_smul_homog hG, nd_smul, norm_mul, mul_pow, norm_prod]
  have h1 : (∏ k, ‖c k ^ a k‖) ^ 2 = ∏ k, ‖c k‖ ^ (2 * a k) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm]
  have hne : (∏ k, ‖c k‖ ^ (2 * a k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hc k))
  rw [h1, mul_div_mul_left _ _ hne]
end PositivityTheory.Xgp.c_bm_exists_boundary
