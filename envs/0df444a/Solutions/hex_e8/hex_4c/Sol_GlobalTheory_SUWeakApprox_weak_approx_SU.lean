-- Prove2me | solution 1 for GlobalTheory.SUWeakApprox.weak_approx_SU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:21.975936+00:00
-- url     : https://prove2.me/submissions/ff26054a-7b70-4c35-9ee8-ee5d1662fc0f

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroup
import Theorems.hex_fc.hex_3a.Thm_GlobalTheory_SUWeakApprox_sigR_inclR
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_SUWeakApprox_continuous_sigR
import Theorems.hex_9b.hex_3b.Thm_GlobalTheory_SUWeakApprox_mem_closure_trunc
import Theorems.hex_a3.hex_36.Thm_GlobalTheory_SUWeakApprox_isInducing_val
import Theorems.hex_e9.hex_5b.Thm_GlobalTheory_SUWeakApprox_unitary_trunc
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_AdelicUnitaryTop_continuous_sigR
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_PlaceApprox_continuous_locAdele
import Theorems.hex_81.hex_b3.Thm_GlobalTheory_PlaceApprox_mul_eq_locAdele
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_Published_StrongApprox_sigR_algebraMap
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_SUSuppSub_mem_SUSupp_iff
import Theorems.hex_94.hex_90.Thm_GroundTheory_Global_denseRange_algebraMap_prod_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUWeakApprox
open Matrix
open Formalism.UG hiding sigR evalV
namespace GlobalTheory.SUWeakApprox
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (T₁ : Finset (InfinitePlace F)) (T₂ : Finset (HeightOneSpectrum (𝓞 F))) (η : AF F), IsPlacesIdem T₁ T₂ η → ∀ h ∈ SUSupp σ J η, h ∈ closure {x : HA (AF F) σ J | ∃ γ ∈ SURat σ J, (∀ i j, ((HA.mat (AF F) σ J x).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) i j = (1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) i j + algebraMap (AF F) (AF F ⊗[F] E) η * (((HA.mat (AF F) σ J γ).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) - 1) i j)} := by
  intro F E _ _ _ _ _ σ hCM M J hJ T₁ T₂ η hη h hh
  classical
  obtain ⟨-, hE, -, hτ⟩ := hCM
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have hc : ∀ x, σ (σ x) = x := fun x => τ.injective (by rw [hτ, hτ, star_star])
  have hne : ∃ z, σ z ≠ z := by
    by_contra hn
    push Not at hn
    refine IsTotallyComplex.complexEmbedding_not_isReal τ (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))
    have := hτ τ x
    rw [hn] at this
    exact this.symm
  let B : Type := ((v : T₂) → Fv F v.1) × ((w : T₁) → w.1.Completion)
  let π : AF F →ₐ[F] B :=
    AlgHom.prod (AlgHom.pi fun v : T₂ => (evalV F v.1).comp (sndA F))
      (AlgHom.pi fun w : T₁ => (Pi.evalAlgHom F (fun u : InfinitePlace F => u.Completion) w.1).comp (fstA F))
  have hπ : ∀ a, GlobalTheory.PlaceApprox.locAdele T₁ T₂ (π a) = η * a := fun a =>
    (GlobalTheory.PlaceApprox.mul_eq_locAdele hη a).symm
  have hηη : η * η = η := by
    have e : π η = π 1 := by
      refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
      · exact (hη.2.2.1 v.1 v.2).trans (map_one ((evalV F v.1).comp (sndA F))).symm
      · exact (hη.1 w.1 w.2).trans (by rw [map_one]; rfl)
    rw [← hπ, e, hπ, mul_one]
  have a1 : IsOpen {x : B | IsUnit x} := Units.isOpen
  have a2 : ∀ x : B, IsUnit x → ContinuousAt Ring.inverse x := by
    rintro _ ⟨x, rfl⟩
    exact NormedRing.inverse_continuousAt x
  have hJ' : cT (σ : E →+* E) J = J := Matrix.ext fun i j => hJ.1 i j
  obtain ⟨hh1, hh2⟩ := (GlobalTheory.SUSuppSub.mem_SUSupp_iff σ J).1 hh
  have key := mem_closure_trunc (AF F) B π _ (GlobalTheory.PlaceApprox.continuous_locAdele T₁ T₂) η hπ
    (GroundTheory.Global.denseRange_algebraMap_prod_pi (K := F) T₂ T₁) a1 a2 σ hc hne J hJ' hJ.2
    (GlobalTheory.SUSuppSub.mv σ J h) (show HR (AF F) σ J from h).2 (StrongApprox.mem_SUAdelic.1 hh1) hh2
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hu : IsUnit (JR (F := F) (AF F) J).det := by
    unfold JR
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (IsUnit.mk0 _ hJ.2).map _
  have hind : Topology.IsInducing (GlobalTheory.SUSuppSub.mv σ J) :=
    isInducing_val (sigR (AF F) σ) (continuous_sigR _ σ) _ _ (Matrix.nonsing_inv_mul _ hu)
  rw [hind.closure_eq_preimage_closure_image]
  refine closure_mono ?_ key
  rintro _ ⟨γ, hγ, hγ1, rfl⟩
  have hγA : cT (sigR (AF F) σ) (γ.map (inclR (F := F) (AF F))) * JR (F := F) (AF F) J *
      γ.map (inclR (F := F) (AF F)) = JR (F := F) (AF F) J := by
    have e : cT (sigR (AF F) σ) (γ.map (inclR (F := F) (AF F))) =
        (cT (σ : E →+* E) γ).map (inclR (F := F) (AF F)) := by
      ext i j
      exact sigR_inclR _ σ _
    unfold JR
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, hγ]
  have hx := unitary_trunc _ _ _ (algebraMap (AF F) (AF F ⊗[F] E) η) (by rw [← map_mul, hηη])
    (StrongApprox.sigR_algebraMap σ η) hγA
  have hxu : IsUnit (1 + algebraMap (AF F) (AF F ⊗[F] E) η • (γ.map (inclR (F := F) (AF F)) - 1)).det := by
    have := hu
    rw [← hx, det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  let γ₀ : GL (Fin M) E := Matrix.GeneralLinearGroup.mkOfDetNeZero γ (by rw [hγ1]; exact one_ne_zero)
  let γA : HA (AF F) σ J := (⟨bc (inclR (F := F) (AF F)) γ₀, hγA⟩ : HR (AF F) σ J)
  let x : HA (AF F) σ J := (⟨Matrix.GeneralLinearGroup.mk'' _ hxu, hx⟩ : HR (AF F) σ J)
  refine ⟨x, ⟨γA, ⟨StrongApprox.mem_SUAdelic.2 ?_, ⟨γ₀, hγ, rfl⟩⟩, fun i j => rfl⟩, rfl⟩
  change (γ.map (inclR (F := F) (AF F))).det = 1
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hγ1, map_one]
end GlobalTheory.SUWeakApprox
