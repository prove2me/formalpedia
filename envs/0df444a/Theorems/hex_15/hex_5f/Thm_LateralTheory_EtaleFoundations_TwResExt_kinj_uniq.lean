-- Prove2me | Theorems.hex_15.hex_5f.Thm_LateralTheory_EtaleFoundations_TwResExt_kinj_uniq
-- name    : LateralTheory.EtaleFoundations.TwResExt.kinj_uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:08.771104+00:00
-- url     : https://prove2.me/theorems/155f4dfc-1389-5c3c-b695-9ac0ea89edc5
-- title:
--   Tw Res Ext: kinj uniq
-- statement:
--   The Tw Res Ext construction uses the kinj uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveExtensionAlongQuasiIsoFromSingle.lean#L62-L69

import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwResExt
variable {C : Type*} [Category C] [Abelian C]
attribute [local instance] HasDerivedCategory.standard

theorem LateralTheory.EtaleFoundations.TwResExt.kinj_uniq {S T I : CochainComplex C ℤ} [I.IsKInjective] (ε : S ⟶ T) [QuasiIso ε] (m m' : T ⟶ I)
    (h : ε ≫ m = ε ≫ m') : Nonempty (Homotopy m m') := by sorry
