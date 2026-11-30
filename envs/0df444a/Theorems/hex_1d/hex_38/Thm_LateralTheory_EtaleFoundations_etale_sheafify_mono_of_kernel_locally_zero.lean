-- Prove2me | Theorems.hex_1d.hex_38.Thm_LateralTheory_EtaleFoundations_etale_sheafify_mono_of_kernel_locally_zero
-- name    : LateralTheory.EtaleFoundations.etale_sheafify_mono_of_kernel_locally_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:30.667069+00:00
-- url     : https://prove2.me/theorems/1d387bc3-84d4-5a36-9a1d-b7f83a5b0a1e
-- title:
--   Etale Foundations: etale sheafify mono of kernel locally zero
-- statement:
--   The Etale Foundations construction uses the etale sheafify mono of kernel locally zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn.lean#L68-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn.lean#L68-L83

import Definitions.hex_97.hex_90.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotien
import Definitions.hex_a9.hex_8d.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn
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

theorem LateralTheory.EtaleFoundations.etale_sheafify_mono_of_kernel_locally_zero : EtaleSheafifyMonoOfKernelLocallyZeroCriterion := by sorry
