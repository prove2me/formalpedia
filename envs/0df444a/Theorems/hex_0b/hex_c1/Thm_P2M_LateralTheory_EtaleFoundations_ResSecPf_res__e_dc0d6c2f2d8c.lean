-- Prove2me | Theorems.hex_0b.hex_c1.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c
-- name    : P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:52.538235+00:00
-- url     : https://prove2.me/theorems/0bc149f1-a994-43b0-ba27-4ebd29a87cac
-- title:
--   P2 M Lateral Theory Etale Foundations Res Sec Pf res  e dc0d6c2f2d8c: P2 M Lateral Theory Etale Foundations Res Sec Pf res  e dc0d6c2f2d8c
-- statement:
--   The P2 M Lateral Theory Etale Foundations Res Sec Pf res  e dc0d6c2f2d8c construction uses the P2 M Lateral Theory Etale Foundations Res Sec Pf res  e dc0d6c2f2d8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L37-L41

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResSecPf
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c (F : Shv R) :
    resι R F ≫ ((injectiveResolution F).cochainComplexXIso 0 0 rfl).hom = (injectiveResolution F).ι.f 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«ResSecPf».«resι_e» := P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c
