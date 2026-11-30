-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.realX_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:13:53.672189+00:00
-- url     : https://prove2.me/submissions/7cc08cbb-22be-449b-a418-ebc7606275d4

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_1c.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realF_congr
import Theorems.hex_43.hex_fb.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realF_listsum
import Theorems.hex_8b.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realF_comp
import Theorems.hex_a6.hex_df.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_zero
import Theorems.hex_bc.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_add
import Theorems.hex_b5.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_mul
import Theorems.hex_16.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_smul
import Theorems.hex_70.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_one
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_52.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_actA_listsum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
variable {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} {L : R.LevelData (MA.A P (MA.DQ P)) P.r} {o κ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π')
    (hBdd : ∀ X ∈ MA.hatSet P L, ∀ b ∈ Submonoid.closure (MA.bddSet P L), X * b ∈ Submodule.span ℂ (bddHat P L))
    (hHat : ∀ X ∈ MA.hatSet P L, RealX P Bs e L o κ X) :
    ∀ w : List (MA.A P (MA.DQ P)), (∀ a ∈ w, a ∈ MA.hatSet P L) →
      RealX P Bs e L (w.length * o) (w.length * κ) w.prod := by
  have hspan : ∀ c ∈ Submodule.span ℂ (bddHat P L), RealX P Bs e L o κ c := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, X, hX, rfl⟩ := hx
      exact realX_mul hb (hHat X hX)
    | zero => exact realX_zero
    | add x y _ _ h1 h2 => exact realX_add h1 h2
    | smul c x _ h1 => exact realX_smul c h1
  intro w
  induction w with
  | nil => intro _; simpa using realX_one
  | cons a w ih =>
    intro hw
    obtain ⟨ts, hts, hJ⟩ := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have ha := hw a (List.mem_cons_self ..)
    have e1 : (a :: w).length * o = o + w.length * o := by rw [List.length_cons]; ring
    have e2 : (a :: w).length * κ = κ + w.length * κ := by rw [List.length_cons]; ring
    rw [e1, e2]
    refine realF_congr (fun J hJJ => ?_) (realF_listsum ts
      (fun t J => MA.actA P (a * t.1) (Gauge.trJB P Bs e (B.opApply t.2 J))) fun t ht =>
        realF_comp hpl (hts t ht).2 (hspan _ (hBdd a ha _ (hts t ht).1)))
    have hJ' : MA.actA P w.prod (Gauge.trJB P Bs e J) = _ := hJ J hJJ
    show MA.actA P (a :: w).prod (Gauge.trJB P Bs e J) = _
    rw [List.prod_cons, Gauge.actA_mul, hJ', jdh_actA_listsum]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [Gauge.actA_mul]
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
