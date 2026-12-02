-- Prove2me | Theorems.hex_0e.hex_34.Thm_P2M_LateralTheory_E_CechSqPf__d_e657dadba688
-- name    : P2M_LateralTheory_E_CechSqPf__d_e657dadba688
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:22:10.863161+00:00
-- url     : https://prove2.me/theorems/0e34aa9a-7a9f-52a2-b8b4-b3bdde101ef5
-- title:
--   P2 M Lateral Theory E Cech Sq Pf  d e657dadba688: P2 M Lateral Theory E Cech Sq Pf  d e657dadba688
-- statement:
--   The P2 M Lateral Theory E Cech Sq Pf  d e657dadba688 construction uses the P2 M Lateral Theory E Cech Sq Pf  d e657dadba688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L134-L136

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
variable {C D : CommRingCat.{0}} (g : C ⟶ D) {J : Type} [HasWidePushout C (fun _ : J => D) (fun _ => g)]

theorem P2M_LateralTheory_E_CechSqPf__d_e657dadba688 (j : J) {X : CommRingCat.{0}} (f : C ⟶ X) (fs : J → (D ⟶ X)) (w : ∀ j, g ≫ fs j = f) :
    WidePushout.ι (fun _ : J => g) j ≫ WidePushout.desc f fs w = fs j := by sorry

alias «LateralTheory».«E».«CechSqPf».«ιd» := P2M_LateralTheory_E_CechSqPf__d_e657dadba688
