-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedLocSec.locSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:55:01.308915+00:00
-- url     : https://prove2.me/submissions/67130e81-7950-4c0f-b803-caaf46a4d6f2

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_e3.hex_b1.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_iff
import Theorems.hex_9a.hex_41.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_mul
import Theorems.hex_ba.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_div
import Theorems.hex_f2.hex_fa.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_conjT
import Theorems.hex_ae.hex_03.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdv_mulVec
import Theorems.hex_95.hex_51.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdv_smul
import Theorems.hex_62.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_herm
import Theorems.hex_86.hex_16.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_tmat
import Theorems.hex_b6.hex_19.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_normSq
import Theorems.hex_9a.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_herm_out
import Theorems.hex_6f.hex_7a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_add
import Theorems.hex_30.hex_55.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_smul
import Theorems.hex_bf.hex_96.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inv_fix
import Theorems.hex_22.hex_0a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_zeta_lt
import Theorems.hex_7d.hex_53.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_first_section_hermitian_facts
import Theorems.hex_9f.hex_82.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_second_section_hermitian_facts
import Theorems.hex_aa.hex_3a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_qf_pos
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_e3.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_zeta_eq
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_d2.hex_6a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_right
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_5c.hex_d8.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_symm
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inv_fix
import Theorems.hex_0d.hex_79.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_qrefl_mem
import Theorems.hex_4e.hex_b6.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_qrefl_mulVec
import Theorems.hex_ba.hex_ec.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_herm
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.NFRadRedLocSec
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Trans
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
variable {H}
end Trans
section Smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {s : Set X} {m : ℕ}
end Smooth
section Main
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
private lemma hpk_conjTranspose_hpk_mul_eq_one_of_mem_uh {X : Q.Mx k r} (hX : X ∈ UH (Hpk k r)) :
    Hpk k r * Xᴴ * Hpk k r * X = 1 ∧ X * (Hpk k r * Xᴴ * Hpk k r) = 1 := by
  have hX' : Xᴴ * Hpk k r * X = Hpk k r := hX
  have h1 : Hpk k r * Xᴴ * Hpk k r * X = 1 := by
    calc Hpk k r * Xᴴ * Hpk k r * X = Hpk k r * (Xᴴ * Hpk k r * X) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hX', GBasic.Hpk_sq]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩
end Main
end Formalism.FourierDecayAlt.P.NFRadRedLocSec
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedLocSec
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFRadRedLocSec
theorem _root_.solution : NFRadRedS.LocSec := by
  intro k r z z' μsec _hk hz hz' hT _hT' hsec g₀ hg₀ hG₀
  have hH := GBasic.Hpk_herm k r
  have hTc : ((Tz k r z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'

  have hζ : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => zetaL k r z z' (Fin.last r) g) Set.univ := by
    have e : (fun g : Q.Mx k r => zetaL k r z z' (Fin.last r) g) = fun g => herm (Hpk k r) (g *ᵥ z') z :=
      funext fun g => NFRadRedA.zeta_eq g
    rw [e]
    exact cd_herm _ (cdv_mulVec (F := fun g : Q.Mx k r => g) contDiffOn_id z') contDiffOn_const
  have hGs : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => GGl k r z z' g) Set.univ :=
    (cd_normSq.comp_contDiffOn hζ).sub contDiffOn_const
  have hWo : IsOpen {g : Q.Mx k r | 0 < GGl k r z z' g} := isOpen_lt continuous_const (continuousOn_univ.1 hGs.continuousOn)
  have hμs : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => muZ k r μsec (zetaL k r z z' (Fin.last r) g)) {g : Q.Mx k r | 0 < GGl k r z z' g} := by
    refine cdm_iff.2 fun i j => ?_
    simp only [muZ, B2.embWb]
    split_ifs
    · exact (hsec.1 _ _).comp (hζ.mono (Set.subset_univ _)) (by intro g hg; exact zeta_lt hg)
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hcs : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => zetaL k r z z' (Fin.last r) g / (Tz k r z : ℂ)) {g : Q.Mx k r | 0 < GGl k r z z' g} :=
    cd_div (hζ.mono (Set.subset_univ _)) contDiffOn_const fun _ _ => hTc
  have hu1s : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => u1 k r z z' μsec g) {g : Q.Mx k r | 0 < GGl k r z z' g} := by
    unfold u1
    exact (cdv_mulVec hμs z').add (cdv_smul hcs contDiffOn_const)
  have hu2s : ∀ a₀ : Q.Mx k r, ContDiffOn ℝ ∞ (fun g : Q.Mx k r => u2 k r z z' a₀ g) {g : Q.Mx k r | 0 < GGl k r z z' g} := by
    intro a₀
    unfold u2
    exact (cdv_mulVec (cdm_mul (F := fun _ => a₀⁻¹) (G := fun g => g) contDiffOn_const contDiffOn_id) z').add
      (cdv_smul hcs contDiffOn_const)
  have hqs : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => qf k r z z' g) Set.univ := by
    unfold qf
    exact ((cd_normSq.comp_contDiffOn hζ).sub contDiffOn_const).div_const _

  obtain ⟨h1q, h1z, h1w⟩ := first_section_hermitian_facts hz hz' hT hsec hG₀
  have hq₀ := qf_pos hT hG₀
  have hqc : ((qf k r z z' g₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq₀.ne'
  have hone : (1 : Q.Mx k r) ∈ UWset k r z :=
    ⟨by show (1 : Q.Mx k r)ᴴ * Hpk k r * 1 = Hpk k r; simp,
      fun a => ⟨Matrix.one_mulVec _, Matrix.one_mulVec _⟩, Matrix.one_mulVec _⟩
  have hmI : ∀ a : Fin r, ¬ TwoByOneBlock.mid k r (eI k r a) := fun a h =>
    absurd h.1 (by show ¬ r ≤ a.val; omega)
  have hmS : ∀ a : Fin r, ¬ TwoByOneBlock.mid k r (esI k r a) := fun a h =>
    absurd h.2 (by show ¬ 2 * r + k - a.val ≤ r + k; omega)
  obtain ⟨a₀, ha₀, hne⟩ : ∃ a₀ ∈ UWset k r z,
      herm (Hpk k r) (u1 k r z z' μsec g₀) (u2 k r z z' a₀ g₀) ≠ 0 := by
    by_cases h0 : herm (Hpk k r) (u1 k r z z' μsec g₀) (u2 k r z z' 1 g₀) = 0
    ·
      obtain ⟨h2q, h2z, h2w⟩ := second_section_hermitian_facts hz hz' hT hone hg₀
      have h21 : herm (Hpk k r) (u2 k r z z' 1 g₀) (u1 k r z z' μsec g₀) = 0 := by
        rw [TwoByOneBlock.herm_symm (Hpk k r) hH, h0, star_zero]
      have hsq : star ((qf k r z z' g₀ : ℝ) : ℂ) = qf k r z z' g₀ := Complex.conj_ofReal _
      have hdd : herm (Hpk k r) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) =
          2 * ((qf k r z z' g₀ : ℝ) : ℂ) := by
        rw [TwoByOneBlock.herm_add_left, TwoByOneBlock.herm_add_right, TwoByOneBlock.herm_add_right, TwoByOneBlock.herm_smul_left,
          TwoByOneBlock.herm_smul_left, TwoByOneBlock.herm_smul_right, TwoByOneBlock.herm_smul_right, h1q, h2q, h0, h21, star_neg, star_one]
        ring
      have hcond : -1 / ((qf k r z z' g₀ : ℝ) : ℂ) + star (-1 / ((qf k r z z' g₀ : ℝ) : ℂ)) +
          -1 / ((qf k r z z' g₀ : ℝ) : ℂ) * star (-1 / ((qf k r z z' g₀ : ℝ) : ℂ)) *
            herm (Hpk k r) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) = 0 := by
        rw [star_div₀, star_neg, star_one, hsq, hdd]
        field_simp
        ring
      obtain ⟨R, hRdef⟩ : ∃ R : Q.Mx k r, R = TwoByOneBlock.qrefl (Hpk k r) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀)
          (-1 / ((qf k r z z' g₀ : ℝ) : ℂ)) := ⟨_, rfl⟩
      have hRmem : R ∈ UH (Hpk k r) := by
        rw [hRdef]
        exact TwoByOneBlock.qrefl_mem _ hH _ _ hcond
      have hRfix : ∀ x, herm (Hpk k r) x (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) = 0 → R *ᵥ x = x := by
        intro x hx
        rw [hRdef, TwoByOneBlock.qrefl_mulVec, hx, mul_zero, zero_smul, add_zero]
      have hdW : inWb k r (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) := inWb_add h1w (inWb_smul _ h2w)
      have hzd : herm (Hpk k r) z (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) = 0 := by
        rw [TwoByOneBlock.herm_add_right, TwoByOneBlock.herm_smul_right, h1z, h2z]
        ring
      have hR : R ∈ UWset k r z :=
        ⟨hRmem, fun a => ⟨hRfix _ (herm_out hdW (hmI a)), hRfix _ (herm_out hdW (hmS a))⟩, hRfix _ hzd⟩
      have hv1d : herm (Hpk k r) (u1 k r z z' μsec g₀) (u1 k r z z' μsec g₀ + (-1 : ℂ) • u2 k r z z' 1 g₀) = ((qf k r z z' g₀ : ℝ) : ℂ) := by
        rw [TwoByOneBlock.herm_add_right, TwoByOneBlock.herm_smul_right, h1q, h0]
        ring
      have hRv1 : R *ᵥ u1 k r z z' μsec g₀ = u2 k r z z' 1 g₀ := by
        rw [hRdef, TwoByOneBlock.qrefl_mulVec, hv1d, div_mul_cancel₀ _ hqc]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdR : IsUnit R.det := Matrix.isUnit_det_of_left_inverse (hpk_conjTranspose_hpk_mul_eq_one_of_mem_uh hRmem).1
      have hRi : R⁻¹ *ᵥ u2 k r z z' 1 g₀ = u1 k r z z' μsec g₀ := inv_fix hdR hRv1
      have hRz : R⁻¹ *ᵥ z = z := inv_fix hdR (hRfix z hzd)
      have hu2R : u2 k r z z' R g₀ = R⁻¹ *ᵥ u2 k r z z' 1 g₀ := by
        unfold u2
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hRz, inv_one, Matrix.one_mul, Matrix.mulVec_mulVec]
      refine ⟨R, hR, ?_⟩
      rw [hu2R, hRi, h1q]
      exact hqc
    · exact ⟨1, hone, h0⟩

  have hfc : ContinuousOn (fun g : Q.Mx k r => herm (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g)) {g : Q.Mx k r | 0 < GGl k r z z' g} :=
    (cd_herm (n := ∞) _ hu1s (hu2s a₀)).continuousOn
  have haS : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => af k r z z' μsec a₀ g) ({g : Q.Mx k r | 0 < GGl k r z z' g} ∩ (fun g : Q.Mx k r => herm (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g)) ⁻¹' {0}ᶜ) := by
    unfold af
    exact cdm_mul (F := fun _ => a₀) contDiffOn_const
      (cdm_tmat _ (hu1s.mono fun x hx => hx.1) ((hu2s a₀).mono fun x hx => hx.1) (hqs.mono (Set.subset_univ _))
        (fun g hg => hg.2) (fun g hg => qf_pos hT hg.1))
  have hbS : ContDiffOn ℝ ∞ (fun g : Q.Mx k r => bf k r z z' μsec a₀ g) ({g : Q.Mx k r | 0 < GGl k r z z' g} ∩ (fun g : Q.Mx k r => herm (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g)) ⁻¹' {0}ᶜ) := by
    unfold bf
    exact cdm_mul (cdm_mul (cdm_mul contDiffOn_const (cdm_conjT (cdm_mul haS (hμs.mono fun x hx => hx.1))))
      contDiffOn_const) (G := fun g => g) contDiffOn_id
  refine ⟨{g : Q.Mx k r | 0 < GGl k r z z' g} ∩ (fun g : Q.Mx k r => herm (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g)) ⁻¹' {0}ᶜ, hfc.isOpen_inter_preimage hWo isOpen_compl_singleton, ⟨hG₀, hne⟩,
    fun g => af k r z z' μsec a₀ g, fun g => bf k r z z' μsec a₀ g, haS, hbS, ?_⟩
  intro g hg hgl hG
  exact pt hz hz' hT hsec ha₀ hgl hG hg.2
end Formalism.FourierDecayAlt.P.NFRadRedLocSec
