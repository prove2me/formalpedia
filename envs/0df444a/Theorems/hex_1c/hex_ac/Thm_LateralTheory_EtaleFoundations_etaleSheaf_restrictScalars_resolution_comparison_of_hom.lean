-- Prove2me | Theorems.hex_1c.hex_ac.Thm_LateralTheory_EtaleFoundations_etaleSheaf_restrictScalars_resolution_comparison_of_hom
-- name    : LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_resolution_comparison_of_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:55.407914+00:00
-- url     : https://prove2.me/theorems/1cac85e1-3b93-4cb1-aff7-20462b79fb44
-- title:
--   Etale Foundations: etale Sheaf restrict Scalars resolution comparison of hom
-- statement:
--   The Etale Foundations construction uses the etale Sheaf restrict Scalars resolution comparison of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsInjectiveResolutionHomE.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsInjectiveResolutionHomE.lean#L13-L27

import Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
import Definitions.hex_90.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsInjectiveResolutionHomE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_resolution_comparison_of_hom (hH : EtaleSheafRestrictScalarsInjectiveResolutionHomExists) : EtaleRestrictScalarsResolutionCompatible := by sorry
