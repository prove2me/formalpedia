-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.map_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:14:11.456656+00:00
-- url     : https://prove2.me/submissions/40ab7c5c-d62a-4819-be92-6c811757a449

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_26.hex_12.Thm_GlobalTheory_CompanionTheory_ContUniv_toZModPow_rep
import Theorems.hex_81.hex_26.Thm_GlobalTheory_CompanionTheory_ContUniv_map_mem_span
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_ind
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_toCont
import Theorems.hex_d7.hex_04.Thm_GlobalTheory_CompanionTheory_ContUniv_exists_period
import Theorems.hex_b5.hex_da.Thm_GlobalTheory_CompanionTheory_ContUniv_mem_span_pi_pow
import Theorems.hex_a0.hex_f0.Thm_GlobalTheory_CompanionTheory_ContUniv_smodEq_iff
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_CompanionTheory_PadicShift_exists_period
import Theorems.hex_24.hex_d3.Thm_GlobalTheory_CompanionTheory_TiltCompl_smodEq_iff
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution {A t : PAlg l} (ψ ψ' : A.cont ℤ_[l] ⟶ t)
    (h1 : A.toCont ℤ_[l] ≫ ψ = A.toCont ℤ_[l] ≫ ψ')
    (h2 : ∀ m c, Hom.f ψ (ind A m c) = Hom.f ψ' (ind A m c)) : ψ = ψ' := by
  haveI : IsAdicComplete (Ideal.span {t.pi}) t.A := t.compl
  have hconst : ∀ x, Hom.f ψ (Hom.f (A.toCont ℤ_[l]) x) = Hom.f ψ' (Hom.f (A.toCont ℤ_[l]) x) :=
    fun x => congrArg (fun g : A ⟶ t => Hom.f g x) h1
  refine Hom.ext (RingHom.ext fun f => ?_)
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {t.pi}) t.A) _ fun k => ?_
  refine smodEq_iff.2 ?_
  rw [sub_zero]
  obtain ⟨M, hM⟩ := exists_period A f k
  let g : (A.cont ℤ_[l]).A := ∑ c, ind A M c * Hom.f (A.toCont ℤ_[l]) (Hom.f (A.evCont (rep c)) f)
  have hg : Hom.f ψ g = Hom.f ψ' g := by
    simp only [g, map_sum, map_mul, h2, hconst]
  have hfg : f - g ∈ Ideal.span {(A.cont ℤ_[l]).pi ^ k} := by
    refine (mem_span_pi_pow A k _).2 fun z => ?_
    have : Hom.f (A.evCont z) g = Hom.f (A.evCont (rep (PadicInt.toZModPow M z))) f := by
      simp only [g, map_sum, map_mul, ev_toCont, ev_ind]
      rw [Finset.sum_eq_single (PadicInt.toZModPow M z)]
      · simp
      · intro c _ hc
        rw [if_neg hc.symm, zero_mul]
      · simp
    rw [map_sub, this]
    exact hM _ _ (toZModPow_rep _).symm
  have h3 := map_mem_span ψ hfg
  have h4 := map_mem_span ψ' hfg
  have := sub_mem h3 h4
  rw [map_sub, map_sub, hg, sub_sub_sub_cancel_right] at this
  exact this
end GlobalTheory.CompanionTheory.ContUniv
