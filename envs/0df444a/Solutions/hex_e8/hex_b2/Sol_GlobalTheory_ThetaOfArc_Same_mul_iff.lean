-- Prove2me | solution 1 for GlobalTheory.ThetaOfArc.Same.mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:30:08.588165+00:00
-- url     : https://prove2.me/submissions/31941b7d-e88d-48b1-9316-17f3082cefe2

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ThetaOfArc_sectionOfLineBundleOne_iff_germs_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_a7.Thm_GlobalTheory_ThetaUnit_mem_chart_one
import Theorems.hex_49.hex_0c.Thm_GlobalTheory_ThickDiv_resTop_scal
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_secIsMul_gs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ThetaOfArc
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit IsLocalRing
variable {X : Scheme.{0}} {L : LB X}
variable {L' : LB X}
namespace GlobalTheory.ThetaOfArc
namespace Same
theorem _root_.solution (h : L = L') {R : Type} [CommRing R] (p : X ⟶ Sp R) (r : R) {σ σ' : H0 L 1} {θ θ' : L'.Sec}
    (h₁ : Same σ θ) (h₂ : Same σ' θ') : SecIsMul p r σ' σ ↔ ∀ i, θ'.f i = constFn p _ r * θ.f i := by
  subst h
  obtain ⟨_, a₁, ⟨⟩⟩ := h₁
  obtain ⟨_, a₂, ⟨⟩⟩ := h₂
  refine ⟨fun hm k => fn_ext fun y hy => ?_, fun hm j => ?_⟩
  · refine (sectionOfLineBundleOne_iff_germs_eq.1 a₂ y k hy).symm.trans
      ((secIsMul_gs hm (𝟙 X) y (fun _ => k) (mem_chart_one (𝟙 X) y hy)).trans (Eq.symm ?_))
    exact (gs_mul (𝟙 X) y _ hy _ _).trans
      (congrArg₂ (· * ·) (gs_constFn p _ (𝟙 X) y hy r) (sectionOfLineBundleOne_iff_germs_eq.1 a₁ y k hy).symm)
  · obtain ⟨k, rfl⟩ : ∃ k', j = fun _ => k' := ⟨j 0, funext fun i => congrArg j (Subsingleton.elim i 0)⟩
    rw [ThickDiv.resTop_scal]
    refine fn_ext fun y hy => ?_
    have hk : y ∈ L.U k := Set.mem_iInter.1 hy 0
    refine (sectionOfLineBundleOne_iff_germs_eq.1 a₂ y k hk).trans ((congrArg _ (hm k)).trans ((gs_mul (𝟙 X) y _ hk _ _).trans
      (Eq.symm ((gs_mul (𝟙 X) y _ hy _ _).trans (congrArg₂ (· * ·) ?_ (sectionOfLineBundleOne_iff_germs_eq.1 a₁ y k hk))))))
    exact (gs_constFn p _ (𝟙 X) y hy r).trans (gs_constFn p _ (𝟙 X) y hk r).symm
end Same
end GlobalTheory.ThetaOfArc
