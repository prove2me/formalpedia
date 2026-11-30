-- Prove2me | solution 1 for GlobalTheory.JetVal.isValueAt_jetPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:54.226116+00:00
-- url     : https://prove2.me/submissions/2674eac6-4e66-44fb-9a8c-1ce13d069317

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_9d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsValueAtJetPointCmFrameSection
import Theorems.hex_bb.hex_ef.Thm_GlobalTheory_JetVal_isPullSec_pullSecLP
import Theorems.hex_bd.hex_f7.Thm_GlobalTheory_JetVal_isValueAt_jet
import Theorems.hex_47.hex_29.Thm_GlobalTheory_JetVal_isHolFam_lftJ
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_JetVal_jetN_one
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_32.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetPt_closedPoint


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
open GlobalTheory GlobalTheory.JetVal
open AlgebraicGeometry CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
open ReciprocityTheory.ChartRestriction.G.TB.ValAt
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.JetVal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra c.F ℂ] (y : FrPt Xo c ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (el : Fin g ≃ Lt1 Dw) (Φ : AnPt y g ty el), ∀ (m k : ℕ) (F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (ptO Xo y.x))) (θ : (Fin g → ℂ) → ℂ) (τ : LB.Gen (LB.LinComb Xo.univ.t.PP.L (K := Fin 1) (fun _ => (Φ.jx m).left) fun _ => (k : ℤ))), Φ.toAnFr.Rd k F θ → Φ.toAnFr.JetRd (n := 1) m (fun _ : Fin 1 => (Φ.jx m).left) (fun _ => (k : ℤ)) τ (fun _ => LinearMap.proj 0) → ∃ F' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (jO y g m 1)), IsPullSec Xo.univ.t.G Xo.univ.t.PP.L k (jBase y g m 1 ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F F' ∧ IsValueAt Xo.univ.t.G Xo.univ.t.PP.L k F' (Φ.jx m) τ (toΓ _ (jetOf m θ)) := by
  intro E _ _ _ H Dw l Xo c _ y g ty el Φ m k F θ τ hF hτ
  have he : ∀ z, (Φ.e z).left ≫ Xo.univ.t.G.hom = y.x := fun z => Over.w (Φ.e z)
  refine ⟨pullSecLP _ _ _ _ (whiskerRight_snd _ _) F, isPullSec_pullSecLP _ _ _ _ _ F, ?_⟩
  refine isValueAt_jet Xo.univ.t.PP.L (fun z => (Φ.e z).left) Φ.hol he (isHolFam_lftJ _ he Φ.hol) m k F _
    (isPullSec_pullSecLP _ _ _ _ _ F) θ Φ.fr Φ.fr_hol Φ.fr_ne hF τ fun j h => ?_
  have hmem : jetPt (fun z => (Φ.e z).left) Φ.hol m (IsLocalRing.closedPoint _) ∈ Xo.univ.t.PP.L.U (j 0) :=
    Set.mem_iInter.1 (h trivial) 0
  rw [jetPt_closedPoint] at hmem
  have hA : ContDiffAt ℂ ω (Φ.fr (j 0)) 0 :=
    (ReciprocityTheory.AnForm.Osgood.osgood g {z | ⊤ ≤ (Φ.e z).left ⁻¹ᵁ Xo.univ.t.PP.L.U (j 0)} (Φ.fr (j 0))
      (Φ.hol (Xo.univ.t.PP.L.U (j 0)) 0).1 (Φ.fr_hol (j 0)) 0 (top_le_of_mem hmem)).contDiffAt
  refine (hτ.2 j h).trans (congrArg _ ?_)
  rw [← jetN_one m (hA.pow k)]
  congr 1
  funext w
  simp
end GlobalTheory.JetVal
