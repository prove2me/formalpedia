-- Prove2me | Theorems.hex_48.hex_71.Thm_LateralTheory_E_StepKPf_ChasePf_kerU
-- name    : LateralTheory.E.StepKPf.ChasePf.kerU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:32.727133+00:00
-- url     : https://prove2.me/theorems/487190f6-a8ea-52c6-9d65-196672f9a68f
-- title:
--   Chase Pf: ker U
-- statement:
--   The Chase Pf construction uses the ker U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L25-L33

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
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
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf LateralTheory.E.StepKPf.ChasePf
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.StepKPf.ChasePf.kerU {q : ℕ} {D : J ⥤ Scheme.{0}} {c : Cone D} {j0 : J} {X : Scheme.{0}} {e : D.obj j0 ≅ X} {U : X.Opens}
    (hR : RC q c e U) {n i : ℤ} {k : J} (f : k ⟶ j0) (y : Ht q (sch.obj (D.obj k)) n i)
    (hy : pull _ (sch.map (c.π.app k)) _ _ y = 0) : ∃ (l : J) (a : l ⟶ k),
      pull _ (sch.map (lv D e U (a ≫ f)).ι) _ _ (pull _ (sch.map (D.map a)) _ _ y) = 0 := by sorry
