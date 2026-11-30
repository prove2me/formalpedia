-- Prove2me | solution 1 for GlobalTheory.DieudonneTest.setting_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:36.236136+00:00
-- url     : https://prove2.me/submissions/797284f6-3ce8-43b8-a109-2d716b77a08d

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
namespace GlobalTheory.DieudonneTest
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ∃ (C : Type) (_ : Field C) (_ : IsAlgClosed C) (_ : CharZero C) (v : Valuation C NNReal)
      (O : Type) (_ : CommRing O) (_ : Algebra O C) (_ : v.Integers O)
      (_ : Fact ¬IsUnit (p : O)) (_ : IsAdicComplete (span {(p : O)}) O) (ε : PreTilt O p),
      IsPrimitiveRoot (root ε).untilt p := by
  obtain ⟨h1, h2, ε, hv, hε⟩ := PadicComplexHost.main p
  exact ⟨ℂ_[p], inferInstance, inferInstance, inferInstance, Valued.v, _, inferInstance,
    inferInstance, hv, h1, h2, ε, hε⟩
end GlobalTheory.DieudonneTest
