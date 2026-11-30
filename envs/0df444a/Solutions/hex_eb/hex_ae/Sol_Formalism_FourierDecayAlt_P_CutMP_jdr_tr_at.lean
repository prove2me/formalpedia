-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jdr_tr_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:31:00.851198+00:00
-- url     : https://prove2.me/submissions/1d90d826-59b8-4a81-8e34-ca2e21bc0464

import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_f0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapR
import Theorems.hex_85.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_famR_add
import Theorems.hex_59.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_add
import Theorems.hex_3b.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_add
import Theorems.hex_ab.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_mul
import Theorems.hex_3c.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_gauge_conj_vector_transition
import Theorems.hex_6b.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_gauge_vector_transition_holds
import Theorems.hex_cb.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_quadratic_local_family_holds
import Theorems.hex_4f.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_raw_gauge_smoothness_holds
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hD : JDRDrTr) (hM : JDRModelV) (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq)
    (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
    (he : Gauge.IsFrameB P Bs e)
    (hQQ : ∀ (Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)) (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)), Gauge.FamR P Bs Dc Φ →
      ∀ (Y : ℝ) (a b : Fin 2) (ρ : M.Ty P),
        MA.toSm P (Gauge.rawR P Bs.μsec e (Q.QL P.k P.r Bs.z Bs.z' (Fin.last P.r) (Y : ℂ) a b Φ) ρ) =
          MA.actA P (MA.QQr P (MA.DQ P) (Y : ℂ) a b) (fun ρ' => MA.toSm P (Gauge.rawR P Bs.μsec e Φ ρ')) ρ)
    (L : R.LevelData (MA.A P (MA.DQ P)) P.r) (hL : MA.IsModelLevel P (MA.DQ P) L)
    (Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)) (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (hΦ : Gauge.FamR P Bs Dc Φ)
    (y : ℝ) :
    Gauge.VLem.trR P Bs.μsec e (rhGrp P.k P.r Bs.z Bs.z' (y : ℂ) Φ) =
        MA.actA P (RhM P L y) (Gauge.VLem.trR P Bs.μsec e Φ) ∧
      Gauge.VLem.trR P Bs.μsec e (rhvGrp P.k P.r Bs.z Bs.z' (y : ℂ) Φ) =
        MA.actA P (RhvM P L y) (Gauge.VLem.trR P Bs.μsec e Φ) := by
  have hV := fun b => Gauge.gauge_vector_transition_holds Wp Wq P Bs hpl hk e he Dc Φ hΦ y b
  have hVs := fun a => Gauge.gauge_conj_vector_transition Wp Wq P Bs hpl hk e he Dc Φ hΦ y a
  have hsm := fun (Dc' : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)) (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
    (hΨ : Gauge.FamR P Bs Dc' Ψ) => Gauge.raw_gauge_smoothness_holds Wp Wq P Bs hpl hk e he Dc' Ψ hΨ
  have hql := fun (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (hΨ : Gauge.FamR P Bs Dc Ψ) (a b : Fin 2) =>
    Gauge.quadratic_local_family_holds Wp Wq P Bs hpl hk Dc Ψ hΨ y a b
  obtain ⟨hMv, hMs⟩ := hM P L hL y
  have hsum : ∀ (Ψ₀ Ψ₁ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)), Gauge.FamR P Bs Dc Ψ₀ → Gauge.FamR P Bs Dc Ψ₁ →
      Gauge.FamR P Bs Dc (Ψ₀ + Ψ₁) := fun _ _ h₀ h₁ => Gauge.VLem.famR_add h₀ h₁
  constructor
  · have hF0 := hql _ (hV 0).1 1 0
    have hF1 := hql _ (hV 1).1 1 1
    funext ρ
    show MA.toSm P (Gauge.rawR P Bs.μsec e (dMul (drbF P.r) _) ρ) = _
    rw [(hD Wp Wq P Bs hpl hk e he L hL Dc _ (hsum _ _ hF0 hF1)).1 ρ]
    have e1 : (fun ρ' => MA.toSm P (Gauge.rawR P Bs.μsec e
        (Q.QL P.k P.r Bs.z Bs.z' (Fin.last P.r) (y : ℂ) 1 0 (Q.crd (Q.cmp (Q.vAB P.r (y : ℂ) P.r) 0) Φ) +
          Q.QL P.k P.r Bs.z Bs.z' (Fin.last P.r) (y : ℂ) 1 1 (Q.crd (Q.cmp (Q.vAB P.r (y : ℂ) P.r) 1) Φ)) ρ')) =
        MA.actA P (MA.QQr P (MA.DQ P) (y : ℂ) 1 0 * L.Ar (y : ℂ) + MA.QQr P (MA.DQ P) (y : ℂ) 1 1 * L.Br (y : ℂ))
          (Gauge.VLem.trR P Bs.μsec e Φ) := by
      have := Gauge.VLem.trR_add Bs.μsec e _ _ (hsm _ _ hF0) (hsm _ _ hF1)
      unfold Gauge.VLem.trR at this
      rw [this, Gauge.actA_add, Gauge.actA_mul, Gauge.actA_mul, R.LevelData.Ar, R.LevelData.Br, ← hMv 0, ← hMv 1]
      congr 1
      · funext ρ'; rw [hQQ _ _ (hV 0).1 y 1 0 ρ']; congr 1; funext ρ''; exact (hV 0).2 ρ''
      · funext ρ'; rw [hQQ _ _ (hV 1).1 y 1 1 ρ']; congr 1; funext ρ''; exact (hV 1).2 ρ''
    rw [e1, ← Gauge.actA_mul]
    rfl
  · have hF0 := hql _ (hVs 0).1 0 1
    have hF1 := hql _ (hVs 1).1 1 1
    funext ρ
    show MA.toSm P (Gauge.rawR P Bs.μsec e (dMul (drF P.r) _) ρ) = _
    rw [(hD Wp Wq P Bs hpl hk e he L hL Dc _ (hsum _ _ hF0 hF1)).2 ρ]
    have e1 : (fun ρ' => MA.toSm P (Gauge.rawR P Bs.μsec e
        (Q.QL P.k P.r Bs.z Bs.z' (Fin.last P.r) (y : ℂ) 0 1 (Q.crd (Q.cmp (Q.vABs P.r (y : ℂ) P.r) 0) Φ) +
          Q.QL P.k P.r Bs.z Bs.z' (Fin.last P.r) (y : ℂ) 1 1 (Q.crd (Q.cmp (Q.vABs P.r (y : ℂ) P.r) 1) Φ)) ρ')) =
        MA.actA P (MA.QQr P (MA.DQ P) (y : ℂ) 0 1 * L.Avr (y : ℂ) + MA.QQr P (MA.DQ P) (y : ℂ) 1 1 * L.Bvr (y : ℂ))
          (Gauge.VLem.trR P Bs.μsec e Φ) := by
      have := Gauge.VLem.trR_add Bs.μsec e _ _ (hsm _ _ hF0) (hsm _ _ hF1)
      unfold Gauge.VLem.trR at this
      rw [this, Gauge.actA_add, Gauge.actA_mul, Gauge.actA_mul, R.LevelData.Avr, R.LevelData.Bvr, ← hMs 0, ← hMs 1]
      congr 1
      · funext ρ'; rw [hQQ _ _ (hVs 0).1 y 0 1 ρ']; congr 1; funext ρ''; exact (hVs 0).2 ρ''
      · funext ρ'; rw [hQQ _ _ (hVs 1).1 y 1 1 ρ']; congr 1; funext ρ''; exact (hVs 1).2 ρ''
    rw [e1, ← Gauge.actA_mul]
    rfl
end Formalism.FourierDecayAlt.P.CutMP
