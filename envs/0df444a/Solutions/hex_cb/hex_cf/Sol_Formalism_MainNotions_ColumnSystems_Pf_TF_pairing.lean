-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TF.pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:36:36.305197+00:00
-- url     : https://prove2.me/submissions/1baf0e8b-4628-4ef3-813f-9d63b815fdb7

import Definitions.hex_22.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MulMatQOne
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Theorems.hex_2e.hex_2e.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_kapR_zTen
import Theorems.hex_02.hex_05.Thm_Formalism_GM_DimensionMonotonicity_pol_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9d.hex_b2.Thm_Formalism_L2_G_Model_Bm_eq
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_b0.hex_50.Thm_Formalism_L2_G_Model_Lin_smul
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_G_Model_Mx_det
import Theorems.hex_f6.hex_ce.Thm_Formalism_L2_G_Model_TS_fockR_map
import Theorems.hex_e0.hex_1f.Thm_Formalism_L2_G_Model_TS_tsact_smul_left
import Theorems.hex_b9.hex_68.Thm_Formalism_L2_G_Model_TS_tsact_smul_right
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_20.hex_0b.Thm_Formalism_L2_G_Model_edgeLat_of
import Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg
import Theorems.hex_47.hex_b6.Thm_Formalism_L2_G_Model_la_tw_inv
import Theorems.hex_29.hex_4f.Thm_Formalism_L2_G_Model_la_tw_mul
import Theorems.hex_1a.hex_ab.Thm_Formalism_L2_G_Model_la_tw_transpose
import Theorems.hex_22.hex_4f.Thm_Formalism_L2_G_Model_latDual_colSpan
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_7c.hex_f9.Thm_Formalism_L2_G_Model_lift_eq
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_10.hex_bd.Thm_Formalism_L2_G_Model_tens_Le
import Theorems.hex_9a.hex_6f.Thm_Formalism_L2_G_Model_tensor_lattice_twist_eq
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_a8.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_Avec_eq
import Theorems.hex_45.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_XiH_apply
import Theorems.hex_9e.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_dualM
import Theorems.hex_22.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_fockR_Lin_dual
import Theorems.hex_97.hex_60.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_fock_eq_fockR
import Theorems.hex_6a.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_lift_one
import Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_letterWt_anti
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_da.hex_c6.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_TF_Aa_dual__b2c4d0d2472b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.TF
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det H0_eq_twisted_nabla la_indep)
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Lin_smul Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS
  letterWt_anti tensor_lattice_twist_eq tens_Le edgeLat_of la_tw_mul la_tw_transpose la_tw_inv dE invT_mul_D dual_edgeBasis w_ne p_eq
  pQ_ne kapR kapR_alg lift_eq Bm Bm_eq Mx Mx_det Avec pol_iff thF edgeBasis dual_edge latDual_colSpan)
open Formalism.L2.G.Model.TS
variable {p n' : ℕ} [Fact p.Prime] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {jO : W →+* O} {w : O} {m : ℕ} {TT : Finset (Fin n')} {aT bT : Fin n' → ℕ}
variable (thK : ↥(Pol Kf (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)) ≃ₗ[Kf] ↥(VHH (m := m) Kf TT aT bT))
namespace Formalism.MainNotions.ColumnSystems.Pf.TF
theorem _root_.solution (hS : HidaSetting p n' W Qq O Kf ι σ jO w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ)
    (hthK : ∀ P, ((thK P : ↥(VHH (m := m) Kf TT aT bT)) : MvPolynomial ((TT × Bool) × (Fin (m + 1) × Fin (m + 1))) Kf) =
      Th0 Kf m (vecH TT) (P : MvPolynomial ((TT × Bool) × Fin (m + 1)) Kf))
    (b : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hb : IsUnit b.det)
    (hb' : IsUnit ((b⁻¹).transpose * dE (m + 1) 1 ((p : ℕ) : Qq)).det)
    (Θ Θ' : ↥((Pol (KK O) (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)).restrictScalars O) ≃ₗ[O]
        ↥(VHH (m := m) Kf TT aT bT))
    (hΘ : ∀ F, ((Θ F : ↥(VHH (m := m) Kf TT aT bT)) : MvPolynomial ((TT × Bool) × (Fin (m + 1) × Fin (m + 1))) Kf) =
        thF hS m (vecH TT) (fun x => la_tw ι σ x.1.val.val b) F.1)
    (hΘ' : ∀ F, ((Θ' F : ↥(VHH (m := m) Kf TT aT bT)) : MvPolynomial ((TT × Bool) × (Fin (m + 1) × Fin (m + 1))) Kf) =
        thF hS m (vecH TT) (fun x => la_tw ι σ x.1.val.val ((b⁻¹).transpose * dE (m + 1) 1 ((p : ℕ) : Qq))) F.1)
    (F F' : ↥((Pol (KK O) (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)).restrictScalars O)) (y : O) :
    letI : Algebra (WF p n') O := algOfIdent jO φ
    zTen (KK O) p m TT aT bT *
        fock (liftSubst p n' O w 1 (hhLetters TT) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n'))
            (F : MvPolynomial ((TT × Bool) × Fin (m + 1)) (KK O)))
          (liftSubst p n' O w 1 (hhLetters TT) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n'))
            (F' : MvPolynomial ((TT × Bool) × Fin (m + 1)) (KK O))) = algebraMap O (KK O) y →
    beHH (m := m) p TT aT bT (Θ F) (XiH thK (zK Kf p (kapZ p m TT aT bT) TT aT bT) (Θ' F')) = algebraMap O Kf y := by
  letI : Algebra (WF p n') O := algOfIdent jO φ
  intro hy
  have hw := w_ne hS
  set c := algebraMap O Kf w with hc
  have hF0 := (pol_iff hS _ _ _).1 F.2
  have hF0' := (pol_iff hS _ _ _).1 F'.2
  let P : ↥(Pol Kf (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)) :=
    ⟨Lin (fun x : TT × Bool => Aa x.2 (la_tw ι σ x.1.val.val b)⁻¹) (map (kapR hS) F.1), Lin_Pol _ _ hF0⟩
  let Q : ↥(Pol Kf (ι := TT × Bool) (m + 1) (hhDegs TT aT bT)) :=
    ⟨Lin (fun x : TT × Bool => Aa x.2 (la_tw ι σ x.1.val.val ((b⁻¹).transpose * dE (m + 1) 1 ((p : ℕ) : Qq)))⁻¹)
      (map (kapR hS) F'.1), Lin_Pol _ _ hF0'⟩
  have hP : Θ F = thK P := Subtype.ext (by rw [hΘ, hthK]; rfl)
  have hQ : Θ' F' = thK Q := Subtype.ext (by rw [hΘ', hthK]; rfl)
  have hk := congrArg (kapR hS) hy
  rw [map_mul, kapR_alg, kapR_zTen, fock_eq_fockR, ← fockR_map,
    lift_one hS φ hφ m TT aT bT b hb F.1 F.2, lift_one hS φ hφ m TT aT bT _ hb' F'.1 F'.2,
    tsact_smul_left, tsact_smul_right] at hk
  have hdual : ∀ x : TT × Bool,
      Aa x.2 (la_tw ι σ x.1.val.val ((b⁻¹).transpose * dE (m + 1) 1 ((p : ℕ) : Qq)) * lb_D (m + 1) 1 c) *
        (Aa x.2 (la_tw ι σ x.1.val.val b * lb_D (m + 1) 1 c)).transpose = 1 := by
    intro x
    rw [hc, dualM hS x.1.val.val 1 b hb]
    exact Aa_dual' x.2 _ (by rw [Matrix.det_mul]; exact (la_tw_det _ _ _ _ hb).mul (lb_D_det _ _ _ hw))
  rw [fockR_Lin_dual _ _ hdual] at hk
  unfold beHH
  rw [hP, hQ, map_smul, XiH_apply, smul_eq_mul, ← hk]
  have hpA : (p : Kf) ^ AHH TT aT bT = c ^ Avec (vecH TT) (hhDegs TT aT bT) * c ^ Avec (vecH TT) (hhDegs TT aT bT) := by
    rw [← Avec_eq (m := m), zpow_natCast, p_eq hS]
    ring
  rw [hpA]
  show _ = _ * (_ * (_ * fockR P.1 Q.1))
  ring
end Formalism.MainNotions.ColumnSystems.Pf.TF
