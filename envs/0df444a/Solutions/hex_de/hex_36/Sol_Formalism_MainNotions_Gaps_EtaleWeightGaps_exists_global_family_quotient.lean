-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_global_family_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:14.721635+00:00
-- url     : https://prove2.me/submissions/b69be704-ced6-4394-ac90-22e04119235e

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
import Theorems.hex_3c.hex_55.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_global_family_quotient_bounded
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (large₂ : SizeData₂ D) (S : Scal B)
    (CRm : ℝ) (T : ℕ) (c Gc Ch Ah : ℝ)
    (hS4 : ShortG X ka (X.Thc S.sK ka) (Gc * ka.size))
    (hM : X.Thc S.sK ka ≤ B.Mlat j ka)
    (hG : Gc ≤ WeightFamilies.PPv D large₂ Ch Ah) :
    ∃ (rq : ℕ) (th : Fin rq → B.Mlat j ka),
      ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF).TiedQ large₂ S CRm T c Ch Ah :=
  ⟨_, exists_global_family_quotient_bounded G0 large₂ S CRm T c (Gc * ka.size) Ch Ah hS4 hM
    (mul_le_mul_of_nonneg_right hG (by linarith [ka.one_le_size]))⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
