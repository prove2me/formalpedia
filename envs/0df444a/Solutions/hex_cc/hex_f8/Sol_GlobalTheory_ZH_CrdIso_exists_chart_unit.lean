-- Prove2me | solution 1 for GlobalTheory.ZH.CrdIso.exists_chart_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:05.392366+00:00
-- url     : https://prove2.me/submissions/20ecc9c7-20e6-44e2-b2e4-ee1da601fa1b

import Mathlib
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsChartUnit
import Theorems.hex_e7.hex_9b.Thm_GlobalTheory_ZH_CrdIso_mem_res
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_ZH_CrdIso_exists_pt
import Theorems.hex_b1.hex_6e.Thm_GlobalTheory_ZH_CrdIso_mem_chart
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_ZH_CrdIso_val_prop
import Theorems.hex_90.hex_62.Thm_GlobalTheory_ZH_CrdCalc_isUnit_valR_iff
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdIso
variable {X : Scheme.{0}}
variable {H H' : LB X} {J : Type} {s : J → H.Sec} {s' : J → H'.Sec}
namespace GlobalTheory.ZH.CrdIso
theorem _root_.solution [IsReduced X] (hs : ⨆ j, nonzeroLocus (s j) = ⊤)
    (h : ∀ (K : Type) [Field K] (x : Sp K ⟶ X) (v : J → K), Crd H s x v → Crd H' s' x v)
    (i : H.ι) (i' : H'.ι) : ∃ w : Γ(X, H'.U i' ⊓ H.U i)ˣ, ∀ j,
      resG X inf_le_left ((s' j).f i') = w.val * resG X inf_le_right ((s j).f i) := by
  have hv : ∀ x ∈ H'.U i' ⊓ H.U i, ∃ (K : Type) (_ : Field K) (φ : Γ(X, H'.U i' ⊓ H.U i) →+* K) (c : Kˣ),
      (∀ j, φ (resG X inf_le_left ((s' j).f i')) = c * φ (resG X inf_le_right ((s j).f i))) ∧
      ∀ f, IsUnit (φ f) ↔ x ∈ X.basicOpen f := by
    intro x hx
    obtain ⟨K, _, p, hp⟩ := exists_pt x
    obtain ⟨c, hc⟩ := val_prop h p i i' ((hp _).2 hx.2) ((hp _).2 hx.1)
    refine ⟨K, inferInstance, CrdCalc.valHom p _ ((hp _).2 hx), c, fun j => ?_, fun f => ?_⟩
    · rw [← CrdCalc.valR_eq, ← CrdCalc.valR_eq, CrdCalc.valR_res _ _ ((hp _).2 hx),
        CrdCalc.valR_res _ _ ((hp _).2 hx), hc]
    · rw [← CrdCalc.valR_eq, CrdCalc.isUnit_valR_iff _ _ ((hp _).2 hx), hp]
  apply exists_unit
  · intro x hx
    have : x ∈ ⨆ j, nonzeroLocus (s j) := by rw [hs]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact ⟨j, (mem_res _ _ _).2 ⟨hx, mem_chart _ _ hj hx.2⟩⟩
  · intro j x hx
    have hx' := X.basicOpen_le _ hx
    obtain ⟨K, _, φ, c, hc, hunit⟩ := hv x hx'
    rw [← hunit, hc, Units.isUnit_units_mul, hunit]
    exact hx
  · intro j k
    rw [← sub_eq_zero, ← basicOpen_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx' := X.basicOpen_le _ hx
    obtain ⟨K, _, φ, c, hc, hunit⟩ := hv x hx'
    have := (hunit _).2 hx
    rw [map_sub, map_mul, map_mul, hc, hc] at this
    exact (this.ne_zero (by ring)).elim
end GlobalTheory.ZH.CrdIso
