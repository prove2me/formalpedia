-- Prove2me | solution 1 for GlobalTheory.HeckeSupSt.phiW_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:55.100575+00:00
-- url     : https://prove2.me/submissions/4f711c8b-d0c6-4a7f-be7f-c7aaea2bf3ff

import Mathlib
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.HeckeSupSt
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [iA : Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
omit iA
namespace GlobalTheory.HeckeSupSt
theorem _root_.solution (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) {P : Ideal (NumberField.RingOfIntegers D.host.E)} {p k : ℕ} {f g : T.R ((i : ℕ) + 1)}
    {s : T.Q.c.F} (hr : GeoHecke T ((i : ℕ) + 1) P p k s f g) (h0 : s = 0 ∨ f = 0) (h : GA D (Wc D i)) :
    phiW T i σ hV a g h = 0 := by
  have h1 : rdU (T.U ((i : ℕ) + 1) σ) g = 0 := by
    funext c x
    show (open Classical in if hx : x ∈ ((T.U ((i : ℕ) + 1) σ).X c).dom then
      toC (evR _ _ g ((T.U ((i : ℕ) + 1) σ).un c ⟨x, hx⟩)) else 0) = 0
    split_ifs with hx
    · letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
      haveI : IsAlgClosed (CAt σ) := inferInstanceAs (IsAlgClosed ℂ)
      refine (hr (CAt σ) ((T.U ((i : ℕ) + 1) σ).un c ⟨x, hx⟩)).trans ?_
      rcases h0 with rfl | rfl
      · rw [map_zero, zero_mul]; rfl
      · rw [← zero_smul T.Q.c.F (0 : T.R ((i : ℕ) + 1)), hkVal_smul, map_zero, zero_mul, mul_zero]; rfl
    · rfl
  show T.phiJ _ σ a g _ = 0
  rw [CoreJ.phiJ, h1, map_zero, smul_zero, Pi.zero_apply]
end GlobalTheory.HeckeSupSt
