-- Prove2me | solution 1 for GlobalTheory.LTOmega.eq_zero_of_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:31.77886+00:00
-- url     : https://prove2.me/submissions/2f4e336d-fb8c-4cfd-89fb-d22df20f22f3

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_39.hex_a2.Thm_GlobalTheory_LTTilt_norm_lt_one_of_not_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Prism GlobalTheory.AinfK GlobalTheory.LTTilt GlobalTheory.PZ GlobalTheory.Per.AinfComplete
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {π : ↥(OL K)}
namespace GlobalTheory.LTOmega
theorem _root_.solution {p x : OC l} (hp : ¬ IsUnit p) (h : ∀ n, p ^ n ∣ x) : x = 0 := by
  have hk : ∀ n, ‖(x : ℂ_[l])‖ ≤ ‖(p : ℂ_[l])‖ ^ n := fun n => by
    have := (mem_span_iff_norm _ _).1 (Ideal.mem_span_singleton.2 (h n))
    rwa [SubmonoidClass.coe_pow, norm_pow] at this
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_lt_one_of_not_isUnit p hp)
  exact Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' hlim hk))
end GlobalTheory.LTOmega
