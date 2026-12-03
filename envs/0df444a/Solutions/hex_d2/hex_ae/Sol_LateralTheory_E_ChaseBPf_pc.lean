-- Prove2me | solution 1 for LateralTheory.E.ChaseBPf.pc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T20:40:12.177571+00:00
-- url     : https://prove2.me/submissions/0ee60d16-c3b4-4434-aa2e-3bd34a340c0b

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
namespace LateralTheory.E.ChaseBPf
theorem _root_.solution {R : Type} [CommRing R] {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (F : Shv R) (n : ℤ)
    (x : H R (sch.obj C) F n) :
    pull R (sch.map (a ≫ b)) F n x = pull R (sch.map a) F n (pull R (sch.map b) F n x) := by
  rw [Functor.map_comp, pull_comp]
end LateralTheory.E.ChaseBPf
