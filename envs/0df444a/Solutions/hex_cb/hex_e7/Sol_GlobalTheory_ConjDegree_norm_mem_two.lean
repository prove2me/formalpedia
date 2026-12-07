-- Prove2me | solution 1 for GlobalTheory.ConjDegree.norm_mem_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:03.605678+00:00
-- url     : https://prove2.me/submissions/3ef37089-f5c1-4dbb-8e19-5a7bdd3f350f

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_ConjDegree_om_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_80.Thm_GlobalTheory_ConjNorm_mul_dvd_norm
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_ConjPeriod_conj_inC
import Theorems.hex_bc.hex_e2.Thm_GlobalTheory_ConjPeriod_conj_inK
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_ConjPeriod_conj_mem_Fil_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)
namespace GlobalTheory.ConjDegree
theorem _root_.solution {j : ℕ} {s s' : ↥K.1 →ₐ[ℚ_[l]] Om l} (h : Compat T K j s) (h' : Compat T K j s') (hs : s' ≠ s)
    (z : CK K) (h1 : conj T K j s h (toB K z) ∈ (P.PD K).Fil 1) (h2 : conj T K j s' h' (toB K z) ∈ (P.PD K).Fil 1) :
    uj T j (Algebra.norm (Per.Acris l) z) ∈ (P.PD K).Fil 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ↥(OL K), s' (oK K c) - s (oK K c) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hs (AlgHom.coe_ringHom_injective (ringHom_extK fun c => sub_eq_zero.1 (hn c)))
  obtain ⟨y, hy⟩ := mul_dvd_norm (A := Per.Acris l)
    (((conj T K j s h).comp (toB K)).codRestrict (filZero K) fun x => conj_mem_Fil_zero l P AI T K j s h _)
    (((conj T K j s' h').comp (toB K)).codRestrict (filZero K) fun x => conj_mem_Fil_zero l P AI T K j s' h' _)
    (fun a => Subtype.ext ((conj_inC T K j s' h' a).trans (conj_inC T K j s h a).symm)) (inI K c)
    (IsUnit.of_mul_eq_one ⟨_, om_mem T K (s' (oK K c) - s (oK K c))⁻¹⟩ (Subtype.ext (by
      change (conj T K j s' h' (toB K (inI K c)) - conj T K j s h (toB K (inI K c))) * algebraMap _ _ _ = 1
      rw [← inK_oK, conj_inK, conj_inK, ← map_sub, ← map_mul, mul_inv_cancel₀ hc, map_one]))) z
  have hy' : conj T K j s h (toB K (inC K (Algebra.norm (Per.Acris l) z))) =
      conj T K j s h (toB K z) * conj T K j s' h' (toB K z) * y.1 := congrArg Subtype.val hy
  rw [conj_inC] at hy'
  rw [hy', mul_comm]
  exact mul_mem_left K y.2 ((P.PD K).Fil_mul 1 1 _ _ h1 h2)
end GlobalTheory.ConjDegree
