-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.exists_etale_mono_mu_twist_quotient_of_root_lists_locally_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:43.4478+00:00
-- url     : https://prove2.me/submissions/b15bb40d-68da-4d4a-8b31-3c77865607e4

import Definitions.hex_a9.hex_8d.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn
import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
import Theorems.hex_ec.hex_30.Thm_LateralTheory_EtaleFoundations_mu_root_relation_submodule_etale_locally_zero_of_root_lists
import Theorems.hex_1d.hex_38.Thm_LateralTheory_EtaleFoundations_etale_sheafify_mono_of_kernel_locally_zero
import Theorems.hex_09.hex_d5.Thm_LateralTheory_EtaleFoundations_exists_etale_mono_muTwist_quotient_of_locally_zero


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
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (h : MuRootListProductOneSumEtaleLocallyZero) : ExistsEtaleMonoMuTwistKillingRootRelations :=
  exists_etale_mono_muTwist_quotient_of_locally_zero etale_sheafify_mono_of_kernel_locally_zero (mu_root_relation_submodule_etale_locally_zero_of_root_lists h)
end LateralTheory.EtaleFoundations
