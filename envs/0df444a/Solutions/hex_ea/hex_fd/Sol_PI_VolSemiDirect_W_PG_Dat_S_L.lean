-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.S_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:57:04.918425+00:00
-- url     : https://prove2.me/submissions/211bfe17-9439-4ec1-953c-0a2defc42274

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HeisenbergCoordinatesMul
import Theorems.hex_79.hex_87.Thm_PI_VolSemiDirect_W_PG_Dat_L_apply
import Theorems.hex_8a.hex_58.Thm_PI_VolSemiDirect_W_PG_Dat_h_e_S
import Theorems.hex_4c.hex_8b.Thm_PI_VolSemiDirect_W_PG_Dat_pW_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG PI.VolSemiDirect.W.PG.Dat
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} {D : Dat A n r}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution (H : D.Hyp) {S : (n → A) →ₗ[A] (n → A)} (hS : D.FixEZ S) (hf : ∀ a, S (D.f a) = D.f a)
    (hU : D.Uni S) (w : Fin r → n → A) (s : Fin r → Fin r → A) (u : n → A) :
    S (D.L w s u) = D.L (fun a => S (w a)) s (S u) := by
  rw [L_apply, L_apply, pW_comm H hS hf hU]
  have hw : ∀ a, D.h (S (w a)) (S (D.pW u)) = D.h (w a) (D.pW u) := fun a => hU _ _
  simp only [map_sub, map_add, map_sum, map_smul, hS.1, h_e_S hS hU, hw]
end PI.VolSemiDirect.W.PG.Dat
