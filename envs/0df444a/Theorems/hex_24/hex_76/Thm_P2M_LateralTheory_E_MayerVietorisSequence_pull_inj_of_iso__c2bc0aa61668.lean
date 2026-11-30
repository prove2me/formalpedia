-- Prove2me | Theorems.hex_24.hex_76.Thm_P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668
-- name    : P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:07.53938+00:00
-- url     : https://prove2.me/theorems/2476f2ae-ffef-5d21-907d-5b479bc4d43a
-- title:
--   P2 M Lateral Theory E Mayer Vietoris Sequence pull inj of iso  c2bc0aa61668: P2 M Lateral Theory E Mayer Vietoris Sequence pull inj of iso  c2bc0aa61668
-- statement:
--   The P2 M Lateral Theory E Mayer Vietoris Sequence pull inj of iso  c2bc0aa61668 construction uses the P2 M Lateral Theory E Mayer Vietoris Sequence pull inj of iso  c2bc0aa61668 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L33-L35

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668 {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) :
    Function.Injective (pull R e F n) := by sorry

alias «LateralTheory».«E».«MayerVietorisSequence».«pull_inj_of_iso'» := P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668
