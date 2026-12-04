-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.rootOfUnity_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:49.558128+00:00
-- url     : https://prove2.me/submissions/69a37985-b929-49d6-92c0-5050d1803e25

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_cb.hex_0c.Thm_Formalism_L2_G_LevAtGH_le_top
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (w : D.what₂.places.Pl) (r : D.what₂.LL) {n : ℕ} (hn : 0 < n) (hr : r ^ n = 1) :
    r ∈ intW D.what₂.places w := by
  show 0 ≤ (D.what₂.places.val w) r
  have h1 := congrArg (D.what₂.places.val w) hr
  rw [AddValuation.map_pow, AddValuation.map_one] at h1
  generalize hv : (D.what₂.places.val w) r = x at h1 ⊢
  cases x with
  | top => exact le_top
  | coe a =>
    have h2 : ((n • a : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_nsmul, WithTop.coe_zero]
      exact h1
    have h3 : n • a = 0 := WithTop.coe_injective h2
    have ha : a = 0 := (smul_eq_zero.mp h3).resolve_left hn.ne'
    exact WithTop.coe_nonneg.mpr ha.ge
end PI.UnitaryGroupMassFormula.IAT
