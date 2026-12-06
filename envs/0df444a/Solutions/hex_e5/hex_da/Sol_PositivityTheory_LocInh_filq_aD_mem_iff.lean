-- Prove2me | solution 1 for PositivityTheory.LocInh.filq_aD_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:25:54.411332+00:00
-- url     : https://prove2.me/submissions/90501c5d-a580-4f8d-9c9a-8398bc6c5350

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_47.hex_c6.Thm_PositivityTheory_LocInh_filq_ker_eq
import Theorems.hex_f7.hex_74.Thm_P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2
import Theorems.hex_92.hex_2c.Thm_GroundTheory_PAdicHodge_AInf_ker_fontaineTheta_eq_span_xi
import Theorems.hex_56.hex_44.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_22.hex_41.Thm_GroundTheory_PAdicHodge_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_bc.hex_f5.Thm_P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
import Theorems.hex_87.hex_56.Thm_PositivityTheory_LocInh_ainfMap_injective
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) (a : Ainf l) (n : ℕ) :
    Per6.aD l a ∈ RingHom.ker (Per6.θD l) ^ n ↔ AI.ξ ^ n ∣ a := by
  have hξ := AInf.ker_fontaineTheta_eq_span_xi (untilt_ε AI) (untilt_ε_root_ne_one AI)
  have h1 : Per6.aD l a ∈ RingHom.ker (Per6.θD l) ^ n ↔
      Per6.ainfMap l a ∈ Ideal.span {ACris.xiGen ℂ_[l] l ^ n} := by
    rw [filq_ker_eq, IsPerfectoidField.maximalIdeal_bDeRhamPlus_eq_span ACris.ker_eq_span_xiGen,
      Ideal.span_singleton_pow, ← ACris.algebraMap_dvd_iff, map_pow,
      ← toBDeRhamPlus_mem_span_pow_iff ACris.ker_eq_span_xiGen]
    exact Iff.rfl
  rw [h1, ← Ideal.span_singleton_pow, ← ACris.ker_eq_span_xiGen, hξ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← filq_ainfMap_ξ, ← map_pow]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := ainfMap_surjective c
    exact ⟨b, ainfMap_injective (hc.trans (map_mul _ _ _).symm)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Per6.ainfMap l b, map_mul _ _ _⟩
end PositivityTheory.LocInh
