-- Prove2me | Theorems.hex_27.hex_fe.Thm_LateralTheory_E_ChaseBPf_liftR
-- name    : LateralTheory.E.ChaseBPf.liftR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:54.290095+00:00
-- url     : https://prove2.me/theorems/27fe6c11-ca37-5240-8f2b-8a38a0de2946
-- title:
--   Chase BPf: lift R
-- statement:
--   The Chase BPf construction uses the lift R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L94-L99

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
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.ChaseBPf.liftR {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {q : ℕ}
    {n i : ℤ} {k1 l : J} (f1 : k1 ⟶ j0) (a1 : Ht q (sch.obj (lv D e U f1).toScheme) n i) (g1 : l ⟶ k1) (φ : l ⟶ j0)
    (h : g1 ≫ f1 = φ) : ∃ a' : Ht q (sch.obj (lv D e U φ).toScheme) n i,
      pull _ (sch.map (rL c e U φ)) _ _ a' = pull _ (sch.map (rL c e U f1)) _ _ a1 := by sorry
