-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.snd_dualLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:33.861537+00:00
-- url     : https://prove2.me/submissions/bc788b68-2585-4a36-9ff0-876de822f581

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_fst_dualLift
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution (c : Fin g → ℂ) (a : J1 g) :
    (Chart.dualLift c a).snd = ∑ j, c j * (Chart.dualLift (Pi.single j 1) a).snd := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r =>
    have e : ∀ c' : Fin g → ℂ, Chart.dualLift c' (Ideal.Quotient.mk _ (MvPolynomial.C r)) = algebraMap ℂ (DualNumber ℂ) r :=
      fun c' => (Chart.dualLift c').commutes r
    simp [e, TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have e : ∀ c' : Fin g → ℂ, (Chart.dualLift c' (Ideal.Quotient.mk _ (p * MvPolynomial.X j))).snd =
        Chart.jetAug ℂ (Fin g) 1 (Ideal.Quotient.mk _ p) * c' j := by
      intro c'
      rw [map_mul, map_mul]
      have z := Chart.dualLift_zR c' j
      rw [show (Ideal.Quotient.mk _ (MvPolynomial.X j) : J1 g) = Chart.zR 1 j from rfl, z, TrivSqZeroExt.snd_mul,
        fst_dualLift]
      simp
    simp only [e]
    simp [Pi.single_apply, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
