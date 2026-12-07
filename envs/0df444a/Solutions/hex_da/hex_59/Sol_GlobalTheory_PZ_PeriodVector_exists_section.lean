-- Prove2me | solution 1 for GlobalTheory.PZ.PeriodVector.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:26.3025+00:00
-- url     : https://prove2.me/submissions/4a397c63-5f68-4111-ad91-972258620c7f

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_ef.hex_20.Thm_GlobalTheory_PZ_PeriodVector_exists_eps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_MemLoc_PdModP_exists_eps
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_MemLoc_PhiInj_exists_eps
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F E K B : Type} [Field F] [Field E] [Field K] [CommRing B] [Algebra F E] [Algebra F K] [Algebra E K]
  [IsScalarTower F E K] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
variable (F E K B)
namespace GlobalTheory.PZ.PeriodVector
theorem _root_.solution [FiniteDimensional F E] [CharZero F] :
    ∃ (Q : Type) (_ : CommRing Q) (iL : K →+* Q) (iR : B →+* Q) (sec : Q → K ⊗[F] B),
      (∀ c : E, iR (algebraMap E B c) = iL (algebraMap E K c)) ∧
      (∀ (ι : Type) [Fintype ι] (b : Module.Basis ι E K) (a : ι → B),
        ∑ i, iR (a i) * iL (b i) = 0 → ∀ i, a i = 0) ∧
      (∀ x, sec x = 0 → x = 0) ∧
      (∀ x (c : E), ((1 : K) ⊗ₜ[F] algebraMap E B c) * sec x = algebraMap E K c • sec x) ∧
      ∀ s : B →ₐ[F] B, (∀ c, s (algebraMap E B c) = algebraMap E B c) → ∃ s' : Q →+* Q,
        (∀ c, s' (iL c) = iL c) ∧ (∀ y, s' (iR y) = iR (s y)) ∧ ∀ x c, s' x = iL c * x →
          Algebra.TensorProduct.map (AlgHom.id F K) s (sec x) = c • sec x := by
  obtain ⟨ε, h1, h2, h3⟩ := exists_eps F E K B
  have hsm : ∀ (x : K) (z : K ⊗[F] B), x • z = (x ⊗ₜ[F] (1 : B)) * z := fun x z => Algebra.smul_def x z
  let J : Ideal (K ⊗[F] B) := LinearMap.ker (LinearMap.mul (K ⊗[F] B) _ ε)
  let q := Ideal.Quotient.mk J
  have hq : ∀ x y, q x = q y ↔ ε * x = ε * y := fun x y => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← mul_sub]
    rfl
  let iL : K →+* K ⊗[F] B := Algebra.TensorProduct.includeLeftRingHom
  let iR : B →+* K ⊗[F] B := (Algebra.TensorProduct.includeRight : B →ₐ[F] K ⊗[F] B).toRingHom
  choose z hz using (Ideal.Quotient.mk_surjective : Function.Surjective q)
  refine ⟨(K ⊗[F] B) ⧸ J, inferInstance, q.comp iL, q.comp iR, fun x => ε * z x, fun c => ?_,
    fun ι _ b a h => h3 ι b a ?_, fun x h0 => ?_, fun x c => ?_, fun s hs => ?_⟩
  · change q (1 ⊗ₜ _) = q (_ ⊗ₜ 1)
    rw [hq, mul_comm, ← h1, mul_comm]
  · rw [← mul_zero ε, ← hq, map_zero, ← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = q (1 ⊗ₜ _) * q (_ ⊗ₜ 1)
    rw [← map_mul q, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · rw [← hz x, ← map_zero q, hq, mul_zero]
    exact h0
  · rw [hsm, ← mul_assoc, ← h1, mul_assoc]
  · let s' := (Algebra.TensorProduct.map (AlgHom.id F K) s).toRingHom
    have hε : s' ε = ε := h2 s hs
    let s'' : (K ⊗[F] B) ⧸ J →+* (K ⊗[F] B) ⧸ J :=
      Ideal.Quotient.lift J (q.comp s') fun a ha => by
        have ha' : ε * a = 0 := ha
        rw [RingHom.comp_apply, ← map_zero q, hq, ← hε, ← map_mul s', ha', map_zero, mul_zero]
    have hs'' : ∀ a, s'' (q a) = q (s' a) := fun a => rfl
    refine ⟨s'', fun c => ?_, fun y => rfl, fun x c h6 => ?_⟩
    · change q (c ⊗ₜ s 1) = q (c ⊗ₜ 1)
      rw [map_one]
    · rw [← hz x, hs'', RingHom.comp_apply, ← map_mul q, hq] at h6
      change s' _ = _
      rw [map_mul, hε, h6, hsm, mul_left_comm]
      rfl
end GlobalTheory.PZ.PeriodVector
