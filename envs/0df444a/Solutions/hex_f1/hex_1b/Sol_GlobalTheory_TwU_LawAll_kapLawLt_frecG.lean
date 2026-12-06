-- Prove2me | solution 1 for GlobalTheory.TwU.LawAll.kapLawLt_frecG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:23:27.749667+00:00
-- url     : https://prove2.me/submissions/f2d84e3e-62e9-4a58-bcd2-2fc90c29acd1

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_4c.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latTup_smul
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_b4.hex_c2.Thm_GlobalTheory_T_kernel_theta_unitary_lattice_equivariant
import Theorems.hex_59.hex_83.Thm_GlobalTheory_TwU_DatLoc_const_mul
import Theorems.hex_64.hex_46.Thm_GlobalTheory_TwU_LawAll_frm_move
import Theorems.hex_c9.hex_ba.Thm_GlobalTheory_TwU_LawAll_kerTh_const_mul
import Theorems.hex_90.hex_de.Thm_GlobalTheory_TwU_frecG_eq
import Theorems.hex_24.hex_b8.Thm_P2M_GlobalTheory_TwU_LawAll_SA_C_mul__e87ae3b0a3d1
import Theorems.hex_49.hex_da.Thm_P2M_GlobalTheory_TwU_LawAll_linSub_C_mul__08ce65acdb0c
import Theorems.hex_13.hex_4c.Thm_P2M_GlobalTheory_TwU_LawAll_pSer_const_mul__a853a1247b40
import Theorems.hex_ea.hex_19.Thm_P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4
import Theorems.hex_85.hex_19.Thm_P2M_GlobalTheory_TwU_LawAll_serLaw__0c7efab6cb63
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
namespace GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Move
theorem kerTh_move (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ) {a b : ℕ} (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E))
    (Ξ Ξg : Formalism.L2.Col.HomE D.host.E a b → ℂ)
    (e : Matrix (Fin a) (Fin a) D.host.E) (cΞ : ℂ)
    (hI : kerTh B χ SS cl (SDLat.smulLat e N) (SDLat.smulLat (1 : Matrix (Fin b) (Fin b) D.host.E) N')
      (fun x => cΞ * Ξ (Matrix.toLin' (star (1 : Matrix (Fin b) (Fin b) D.host.E)) ∘ₗ x ∘ₗ Matrix.toLin' e)) =
      TaylorLogMetric.pull D B.tor e 1 (kerTh B χ SS cl N N' (fun x => cΞ * Ξ x))) (hXi : ∀ x, Ξg x = cΞ * Ξ (x ∘ₗ Matrix.toLin' e))
    (z : TaylorLogMetric.VC D a b) :
    kerTh B χ SS cl (SDLat.smulLat e N) N' Ξg z =
      cΞ * kerTh B χ SS cl N N' Ξ (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e (1 : Matrix (Fin b) (Fin b) D.host.E) z) := by
  have hN1 : SDLat.smulLat (1 : Matrix (Fin b) (Fin b) D.host.E) N' = N' := by
    simp [SDLat.smulLat]
  have hXg : (fun x => cΞ * Ξ (Matrix.toLin' (star (1 : Matrix (Fin b) (Fin b) D.host.E)) ∘ₗ x ∘ₗ Matrix.toLin' e)) = Ξg := by
    funext x
    rw [hXi x, star_one, Matrix.toLin'_one, LinearMap.id_comp]
  rw [hN1, hXg] at hI
  rw [hI]
  exact kerTh_const_mul B χ SS cl N N' Ξ cΞ _
end Move
end GlobalTheory.TwU.LawAll
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : letI := fun D : D7 => D.host.cmStar; ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 → TaylorLogMetric.IsChi D χ → B.LatAll → B.VecP χ → B.EqP χ → ∀ (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ), 0 < cl → (∀ Q ∈ SS, Formalism.L2.Col.conjPrime₂ Q ∉ SS) → ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D) (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (Ξ₀ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ) (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v) (c : ℂ_[p]), PairOK X fd B χ SS cl Ξ₀ muT ρ → LamPos X E pos lam ρ → MoveTie X E fd χ lam Ξ₀ muT ρ → letI := wittFractionAlgebraCp p; letI := algKfC E; KapLawLt X ℂ_[p] (thFOf X pos (FrecG E pos fd B χ lam SS cl Ξ₀ muT c)) := by
  intro D cc δ B χ hcv hd12 hδ hχ hLat hVec hEq SS cl hcl hSS p _ X E pos fd lam Ξ₀ muT ρ cS hOK hLP hMT
  intro j hj c0 L La' γ hL hL'
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  obtain ⟨e, cΞ, he, hT, hN, hcΞ, hXi, hsc⟩ := hMT j hj c0 L La' γ hL hL'
  have hLg : (X.Pj j).IsLatTup ((X.Lv.lev j c0).smul γ L) := (Formalism.MainNotions.FormalGroupSystem.Pf.latTup_smul _ _ γ L).2 hL
  obtain ⟨hAdm, hDat, hDiff, hCoef, hsQ, hcQ, -, hFrL⟩ := hOK j hj (c0, L) La' hL hL'
  obtain ⟨-, -, -, -, hsQg, hcQg, -, hFrG⟩ := hOK j hj (c0, (X.Lv.lev j c0).smul γ L) La' hLg hL'
  have hAlg : Formalism.L2.KerInert.AlgEnt D (kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La')) :=
    ⟨GlobalTheory.SCV.analyticOnNhd_of_differentiable hDiff _, hCoef⟩
  have hkQ : scal0 X fd χ muT j (c0, (X.Lv.lev j c0).smul γ L) La' *
      (Base.chiFac χ _ _ (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ * cΞ ∈ TaylorLogMetric.Qbar :=
    TaylorLogMetric.Qbar.mul_mem (TaylorLogMetric.Qbar.mul_mem hsQg (TaylorLogMetric.Qbar.inv_mem hcQg)) hcΞ
  have hsL : scal0 X fd χ muT j (c0, L) La' * (Base.chiFac χ _ _ (fd.kerN j (c0, L)) (fd.kerN (j + 1) La'))⁻¹ ∈ TaylorLogMetric.Qbar :=
    TaylorLogMetric.Qbar.mul_mem hsQ (TaylorLogMetric.Qbar.inv_mem hcQ)
  have hmove : ∀ z, kerTh B χ SS cl (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La')
      (xiM X fd Ξ₀ j (c0, (X.Lv.lev j c0).smul γ L) La') z =
      cΞ * kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La')
        (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e 1 z) := by
    intro z
    rw [hN]
    have h1 : (1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj (j + 1)).m + 1)) D.host.E) *
        star (1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj (j + 1)).m + 1)) D.host.E) = 1 := by
      rw [star_one, mul_one]
    exact kerTh_move D cc δ B χ SS cl _ _ _ _ e cΞ
      (GlobalTheory.T.kernel_theta_unitary_lattice_equivariant D cc δ B χ hcv hd12 hδ hχ hLat hVec hEq SS cl hcl hSS _ _ (fd.kerN j (c0, L)) (fd.kerN (j + 1) La')
        (fun x => cΞ * xiM X fd Ξ₀ j (c0, L) La' x) hAdm (hDat.const_mul cΞ) e 1 he h1) hXi z
  have hserG : (serP lam fun z => scal0 X fd χ muT j (c0, (X.Lv.lev j c0).smul γ L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ *
      kerTh B χ SS cl (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La')
        (xiM X fd Ξ₀ j (c0, (X.Lv.lev j c0).smul γ L) La') z) =
      MvPowerSeries.C (TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c0, (X.Lv.lev j c0).smul γ L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ * cΞ)) *
      linSub (rMat cc δ lam e) (serP lam (kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La'))) := by
    have h1 : (fun z => scal0 X fd χ muT j (c0, (X.Lv.lev j c0).smul γ L) La' *
          (Base.chiFac χ _ _ (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ *
        kerTh B χ SS cl (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La')
          (xiM X fd Ξ₀ j (c0, (X.Lv.lev j c0).smul γ L) La') z) =
        fun z => (scal0 X fd χ muT j (c0, (X.Lv.lev j c0).smul γ L) La' *
          (Base.chiFac χ _ _ (fd.kerN j (c0, (X.Lv.lev j c0).smul γ L)) (fd.kerN (j + 1) La'))⁻¹ * cΞ) *
          kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La')
            (Formalism.L2.KerInert.tPull D (TaylorLogMetric.tor0 D cc δ) e 1 z) := by
      funext z
      rw [hmove z]
      ring
    rw [h1, serLaw' cc δ lam e _ hAlg]
    exact pSer_const_mul' D lam hkQ _
  have hserL : (serP lam fun z => scal0 X fd χ muT j (c0, L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c0, L)) (fd.kerN (j + 1) La'))⁻¹ *
      kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La') z) =
      MvPowerSeries.C (TaylorLogMetric.lamC lam (scal0 X fd χ muT j (c0, L) La' *
        (Base.chiFac χ _ _ (fd.kerN j (c0, L)) (fd.kerN (j + 1) La'))⁻¹)) *
      serP lam (kerTh B χ SS cl (fd.kerN j (c0, L)) (fd.kerN (j + 1) La') (xiM X fd Ξ₀ j (c0, L) La')) :=
    pSer_const_mul' D lam hsL _
  have hFL : ∀ v, IsUnit (fd.frM j (c0, L) v).det := fun v => (hFrL v).1
  have hFG : ∀ v, IsUnit (fd.frM j (c0, (X.Lv.lev j c0).smul γ L) v).det := fun v => (hFrG v).1
  unfold thFOf
  rw [frecG_eq, frecG_eq, hserG, hserL, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, linSub_C_mul', linSub_C_mul', resV_C_mul', resV_C_mul', SA_C_mul', ← mul_assoc, ← map_mul, hsc,
    ← frm_move X E pos fd cc δ lam cS ρ hLP j c0 L La' γ e he hFL hFG hT]
