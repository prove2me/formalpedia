-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain.exists_idele_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:44.16361+00:00
-- url     : https://prove2.me/submissions/43f19c1c-1ac9-427a-b09c-08c304dec72f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_53.hex_76.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureQuotient
import Definitions.hex_fc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescription
import Theorems.hex_85.hex_aa.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_measurableSet_fundD
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_existsUnique_pri_mul_mem
import Theorems.hex_55.hex_c5.Thm_GlobalTheory_CompanionTheory_RankinSelberg_IdeleDomain_lintegral_fundD_lt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
open Ad3.R
namespace GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
theorem _root_.solution : Ad3.R.D0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  unfold Ad3.R.D0
  exact ⟨fundD w, measurableSet_fundD w, existsUnique_pri_mul_mem w,
    fun τ M h0 h1 => lintegral_fundD_lt_top w τ M h0 h1⟩
end GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
