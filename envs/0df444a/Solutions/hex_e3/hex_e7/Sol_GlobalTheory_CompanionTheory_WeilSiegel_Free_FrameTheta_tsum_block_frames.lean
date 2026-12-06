-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta.tsum_block_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:06.436349+00:00
-- url     : https://prove2.me/submissions/8493cbd0-2578-4efa-8628-a12be5666f79

import Mathlib
import Definitions.hex_95.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableEmbeddingOfInjectiveProperStatement
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_2d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureExtensionByScalar
import Theorems.hex_be.hex_79.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_FrameTheta_linearIndependent_gact
import Theorems.hex_1d.hex_1d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_FrameTheta_linearIndependent_consTup
import Theorems.hex_2d.hex_db.Thm_GlobalTheory_CompanionTheory_SW_BlockAlg_exists_consTup_of_gramE
import Theorems.hex_5b.hex_1d.Thm_GlobalTheory_CompanionTheory_SW_BlockAlg_gramE_consTup
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_subst
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_consTup_injective
import Theorems.hex_d1.hex_31.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_gact_inv
import Theorems.hex_b9.hex_c6.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_inv_gact
import Theorems.hex_ec.hex_4e.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gramE_gact
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory.CompanionTheory.SW.ThetaStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
theorem _root_.solution (σ : E →ₐ[F] E) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E) {t : E} (ht : t ≠ 0)
    (T : Matrix (Fin n) (Fin n) E)
    (rr : {y : Fin 1 → Fin (M + 1) → E | gramE σ (blockOne t J) y = fun _ _ => t} →
      UJ (σ : E →+* E) (blockOne t J))
    (hrr : ∀ q, gact σ (rr q) q.1 = fun _ => Fin.cons 1 (fun _ => 0))
    (f : (Fin (n + 1) → Fin (M + 1) → E) → ℝ≥0∞) :
    ∑' Y : framesE σ (blockOne t J) (blockOne t T), f Y.1 =
      ∑' q : {y : Fin 1 → Fin (M + 1) → E | gramE σ (blockOne t J) y = fun _ _ => t},
        ∑' X : framesE σ J T, f (gact σ (rr q)⁻¹ (consTup X.1)) := by
  have hrow : ∀ (q : {y : Fin 1 → Fin (M + 1) → E | gramE σ (blockOne t J) y = fun _ _ => t})
      (X : Fin n → Fin M → E), gact σ (rr q)⁻¹ (consTup X) 0 = q.1 0 := by
    intro q X
    have h := congrArg (gact σ (rr q)⁻¹) (hrr q)
    rw [gact_inv_gact] at h
    exact (congrFun h 0).symm
  let m : {y : Fin 1 → Fin (M + 1) → E | gramE σ (blockOne t J) y = fun _ _ => t} ×
      framesE σ J T → framesE σ (blockOne t J) (blockOne t T) :=
    fun p => ⟨gact σ (rr p.1)⁻¹ (consTup p.2.1),
      linearIndependent_gact σ _ ((linearIndependent_consTup _).2 p.2.2.1), by
      rw [gramE_gact, BlockAlg.gramE_consTup]
      exact congrArg (blockOne t) p.2.2.2⟩
  have hinj : Function.Injective m := by
    rintro ⟨q, X⟩ ⟨q', X'⟩ h
    have h1 : gact σ (rr q)⁻¹ (consTup X.1) = gact σ (rr q')⁻¹ (consTup X'.1) :=
      congrArg Subtype.val h
    have hq : q = q' := by
      apply Subtype.ext
      funext a
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      rw [← hrow q X.1, ← hrow q' X'.1, h1]
    subst hq
    have h2 := congrArg (gact σ (rr q)) h1
    rw [gact_gact_inv, gact_gact_inv] at h2
    exact Prod.ext rfl (Subtype.ext (consTup_injective h2))
  have hsurj : Function.Surjective m := by
    rintro ⟨Y, hYl, hY'⟩
    have hy : gramE σ (blockOne t J) (fun _ : Fin 1 => Y 0) = fun _ _ => t := by
      funext a b
      exact congrFun (congrFun hY' 0) 0
    let q : {y : Fin 1 → Fin (M + 1) → E | gramE σ (blockOne t J) y = fun _ _ => t} := ⟨_, hy⟩
    have h0 : gact σ (rr q) Y 0 = Fin.cons 1 (fun _ => 0) := congrFun (hrr q) 0
    have hG : gramE σ (blockOne t J) (gact σ (rr q) Y) = blockOne t T := by
      rw [gramE_gact]; exact hY'
    obtain ⟨X, hX, hYX⟩ := BlockAlg.exists_consTup_of_gramE σ J ht T _ h0 hG
    have hXl : LinearIndependent E X := by
      rw [← linearIndependent_consTup, ← hYX]
      exact linearIndependent_gact σ _ hYl
    refine ⟨(q, ⟨X, hXl, hX⟩), Subtype.ext ?_⟩
    change gact σ (rr q)⁻¹ (consTup X) = Y
    rw [← hYX, gact_inv_gact]
  let e := Equiv.ofBijective m ⟨hinj, hsurj⟩
  rw [← e.tsum_eq (fun Y => f Y.1), ENNReal.tsum_prod']
  rfl
end GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
