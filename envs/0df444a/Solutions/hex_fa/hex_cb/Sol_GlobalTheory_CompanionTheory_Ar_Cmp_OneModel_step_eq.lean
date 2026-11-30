-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneModel.step_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:57:22.887873+00:00
-- url     : https://prove2.me/submissions/a24ce054-d3fc-44f4-9ddc-837689484506

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_30.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodProjExistsStatementHolds
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_e8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormulaStatement
import Definitions.hex_e1.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilySymmetricStatement
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifferenceStatement
import Definitions.hex_0a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDifferenceTendstoZeroStatement
import Definitions.hex_17.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResolutionStatementHoldsStatement
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_exists_pair_ne
import Theorems.hex_d4.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_samePot_line
import Theorems.hex_97.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_isC2At_of_isPotential
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_continuous_of_smooth
import Theorems.hex_4f.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_continuous_of_smooth
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_67.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_congr_samePot
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_T_intersection_family_defect_formula
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_T_line_isomorphism_defect_function
import Theorems.hex_8d.hex_52.Thm_ReciprocityTheory_AnForm_M_degreeFormula
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e5.hex_a3.Thm_ReciprocityTheory_AnForm_P_mInt_neg_integrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
  GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
theorem _root_.solution (hR : RatRStatement) (hB : ResBridgeStatement) (hG : GoodProjExistsStatement) (hA : AvoidStatement)
    (II : IntersectionSystem) (hI : IsIntersectionFamily (II K ι)) {P : Ideal (MRing ι)} {D : ℕ} {τ : Type}
    {S : AnSys D τ} (Re : Realis S P) (a₁ a₂ : τ) (f g : MRing ι) (d : S.X → ℝ)
    (hiso : IsLineIso P (Re.ref a₁).a (Re.ref a₂).a f g) (hd : S.A.Smooth d)
    (hlog : ∀ x, ∀ u v : MRing ι, u * f - v * g ∈ P → evC (Re.R.lift x x) u ≠ 0 →
      d (Re.π x) = Real.log (‖evC (Re.R.lift x x) v‖ / ‖evC (Re.R.lift x x) u‖ *
        (Re.ref a₂).h (Re.R.lift x x) / (Re.ref a₁).h (Re.R.lift x x)))
    (u : Fin D → τ) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ S.t₀) :
    II K ι P (D + 1) (Fin.snoc (fun j => Re.line (u j) t) (Re.line a₁ t)) -
        II K ι P (D + 1) (Fin.snoc (fun j => Re.line (u j) t) (Re.line a₂ t)) =
      Re.deg * mInt S.A (fun j => S.potT (u j) t) (fun x => S.phT a₁ t x - S.phT a₂ t x - d x) := by
  have hl₁ := Re.line_smooth a₁ t h0 h1
  have hl₂ := Re.line_smooth a₂ t h0 h1
  have hIso : IsLineIso P (Re.line a₁ t).a (Re.line a₂ t).a f g := by
    rw [Re.line_deg, Re.line_deg]
    exact hiso
  obtain ⟨w, hw, -, -⟩ := GlobalTheory.T.line_isomorphism_defect_function K ι P Re.J D Re.R (Re.line a₁ t) (Re.line a₂ t) f g Re.arith.2.1 hIso hl₁ hl₂
  have h := GlobalTheory.T.intersection_family_defect_formula hR hB hG hA K ι (II K ι) hI P Re.J D Re.R (fun j => Re.line (u j) t) (Re.line a₁ t)
    (Re.line a₂ t) f g w Re.arith (fun j => Re.line_smooth _ t h0 h1) hl₁ hl₂ hIso hw
  rw [h]
  have hval : ∀ x, w (Re.R.lift x x) = -(S.phT a₁ t (Re.π x) - S.phT a₂ t (Re.π x) - d (Re.π x)) := by
    intro x
    have hz := Re.R.mem x x (Re.R.mem_U x)
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_pair_ne hiso.2 hz
    have e0 := hw _ hz p q hpq hp
    have e1 := hlog x p q hpq hp
    have r₁ := Re.line_eq a₁ t h0 h1 x
    have r₂ := Re.line_eq a₂ t h0 h1 x
    have hc : 0 < ‖evC (Re.R.lift x x) q‖ / ‖evC (Re.R.lift x x) p‖ :=
      div_pos (norm_pos_iff.2 hq) (norm_pos_iff.2 hp)
    have l₁ := (Re.line a₁ t).pos _ hz.1
    have l₂ := (Re.line a₂ t).pos _ hz.1
    have f₁ := (Re.ref a₁).pos _ hz.1
    have f₂ := (Re.ref a₂).pos _ hz.1
    rw [Real.log_div (mul_pos hc l₂).ne' l₁.ne', Real.log_mul hc.ne' l₂.ne'] at e0
    rw [Real.log_div (mul_pos hc f₂).ne' f₁.ne', Real.log_mul hc.ne' f₂.ne'] at e1
    linarith
  have hpot : ∀ j, IsPotential S.A (S.potT (u j) t) := fun j =>
    isPotentialAdd S.A _ _ (S.sing (u j)).1 (isPotential_ofFun S.A _ ((S.reg (u j)).2.2 t h0 h1).1)
  have hcont : Continuous fun x => -(S.phT a₁ t x - S.phT a₂ t x - d x) :=
    (((continuous_of_smooth S.A ((S.reg a₁).2.2 t h0 h1).1).sub
      (continuous_of_smooth S.A ((S.reg a₂).2.2 t h0 h1).1)).sub (continuous_of_smooth S.A hd)).neg
  have hcongr := (GlobalTheory.CompanionTheory.Ar.PB.mInt_congr_samePot D Re.R.X Re.R.A Set.univ
    (fun j => potOf Re.R (Re.line (u j) t)) (fun j => (S.potT (u j) t).pullback Re.π Re.holo.1)
    (fun x => w (Re.R.lift x x))
    ((fun x => -(S.phT a₁ t x - S.phT a₂ t x - d x)) ∘ Re.π)
    (by simp [IsNull]) (fun j => samePot_line Re (u j) t h0 h1)
    (fun j x _ => isC2At_of_isPotential Re.R.A (isPotentialPullback S.A Re.R.A Re.π Re.holo _ (hpot j)) x)
    (fun x _ => hval x)).1
  rw [hcongr, degreeFormula S.A Re.R.A Re.π Re.holo Re.deg Re.br Re.degree (fun j => S.potT (u j) t) hpot _ hcont,
    mInt_neg_integrand]
  ring
end GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
