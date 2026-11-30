-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedLocSec.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:21:05.173374+00:00
-- url     : https://prove2.me/submissions/e3f4d9ab-df66-48e7-82ae-4422118a749d

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_d6.hex_e3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_tmat_spec
import Theorems.hex_9a.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_herm_out
import Theorems.hex_17.hex_00.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_uh_inv_mem
import Theorems.hex_22.hex_0a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_zeta_lt
import Theorems.hex_7d.hex_53.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_first_section_hermitian_facts
import Theorems.hex_9f.hex_82.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_second_section_hermitian_facts
import Theorems.hex_aa.hex_3a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_qf_pos
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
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
private lemma mul_mem_UH_of_mem_of_mem {X Y : Q.Mx k r} (hX : X ∈ UH (Hpk k r)) (hY : Y ∈ UH (Hpk k r)) :
    X * Y ∈ UH (Hpk k r) := by
  have hX' : Xᴴ * Hpk k r * X = Hpk k r := hX
  have hY' : Yᴴ * Hpk k r * Y = Hpk k r := hY
  show (X * Y)ᴴ * Hpk k r * (X * Y) = Hpk k r
  calc (X * Y)ᴴ * Hpk k r * (X * Y) = Yᴴ * (Xᴴ * Hpk k r * X) * Y := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Hpk k r := by rw [hX', hY']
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
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
namespace Formalism.FourierDecayAlt.P.NFRadRedLocSec
theorem _root_.solution (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hsec : IsSection k r z z' μsec)
    {a₀ : Q.Mx k r} (ha₀ : a₀ ∈ UWset k r z) {g : Q.Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hG : 0 < GGl k r z z' g) (hs : herm (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g) ≠ 0) :
    af k r z z' μsec a₀ g ∈ UWset k r z ∧ bf k r z z' μsec a₀ g ∈ UWset k r z' ∧
      g = af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g) * bf k r z z' μsec a₀ g := by
  have hH := GBasic.Hpk_herm k r
  have hζ := zeta_lt hG
  have hq := qf_pos hT hG
  obtain ⟨h1q, h1z, h1w⟩ := first_section_hermitian_facts hz hz' hT hsec hG
  obtain ⟨h2q, h2z, h2w⟩ := second_section_hermitian_facts hz hz' hT ha₀ hg
  obtain ⟨hTU, hTu, hTx⟩ := tmat_spec hH _ _ _ hq h1q h2q hs
  have ha' : a₀ ∈ UH (Hpk k r) ∧ (∀ a : Fin r, a₀ *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧
      a₀ *ᵥ bvec (esI k r a) = bvec (esI k r a)) ∧ a₀ *ᵥ z = z := ha₀
  have hg' : g ∈ UH (Hpk k r) ∧ ∀ a : Fin r, a.val < (Fin.last r).val →
      g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a) := hg
  have hd0 : IsUnit a₀.det := Matrix.isUnit_det_of_left_inverse (hpk_conjTranspose_hpk_mul_eq_one_of_mem_uh ha'.1).1
  have hμ : muZ k r μsec (zetaL k r z z' (Fin.last r) g) ∈ UH (Hpk k r) ∧ ∀ a : Fin r,
      muZ k r μsec (zetaL k r z z' (Fin.last r) g) *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧
      muZ k r μsec (zetaL k r z z' (Fin.last r) g) *ᵥ bvec (esI k r a) = bvec (esI k r a) :=
    NFRadRedA.muZ_uwb hsec hζ
  have hmI : ∀ a : Fin r, ¬ TwoByOneBlock.mid k r (eI k r a) := fun a h =>
    absurd h.1 (by show ¬ r ≤ a.val; omega)
  have hmS : ∀ a : Fin r, ¬ TwoByOneBlock.mid k r (esI k r a) := fun a h =>
    absurd h.2 (by show ¬ 2 * r + k - a.val ≤ r + k; omega)
  have hTe : ∀ i, ¬ TwoByOneBlock.mid k r i → tmat (Hpk k r) (u1 k r z z' μsec g) (u2 k r z z' a₀ g) (qf k r z z' g) *ᵥ bvec i = bvec i :=
    fun i hi => hTx _ (herm_out h1w hi) (herm_out h2w hi)
  have hTz := hTx z h1z h2z

  have hafU : af k r z z' μsec a₀ g ∈ UH (Hpk k r) := mul_mem_UH_of_mem_of_mem ha'.1 hTU
  have hafe : ∀ a : Fin r, af k r z z' μsec a₀ g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧
      af k r z z' μsec a₀ g *ᵥ bvec (esI k r a) = bvec (esI k r a) := by
    intro a
    unfold af
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTe _ (hmI a), hTe _ (hmS a)]
    exact ha'.2.1 a
  have hafz : af k r z z' μsec a₀ g *ᵥ z = z := by
    unfold af
    rw [← Matrix.mulVec_mulVec, hTz, ha'.2.2]

  have hXU : af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g) ∈ UH (Hpk k r) := mul_mem_UH_of_mem_of_mem hafU hμ.1
  have hXe : ∀ a : Fin r, (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g)) *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧
      (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g)) *ᵥ bvec (esI k r a) = bvec (esI k r a) := by
    intro a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hμ.2 a).1, (hμ.2 a).2]
    exact hafe a
  have hXi := hpk_conjTranspose_hpk_mul_eq_one_of_mem_uh hXU
  have hYU : Hpk k r * (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g))ᴴ * Hpk k r ∈ UH (Hpk k r) := by
    rw [← Matrix.inv_eq_left_inv hXi.1]
    exact uh_inv_mem hXU
  have hYfix : ∀ v, (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g)) *ᵥ v = v →
      (Hpk k r * (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g))ᴴ * Hpk k r) *ᵥ v = v := by
    intro v hv
    conv_lhs => rw [← hv]
    rw [Matrix.mulVec_mulVec, hXi.1, Matrix.one_mulVec]

  have hgz : (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g)) *ᵥ z' = g *ᵥ z' := by
    have hμz : muZ k r μsec (zetaL k r z z' (Fin.last r) g) *ᵥ z' =
        u1 k r z z' μsec g - (zetaL k r z z' (Fin.last r) g / (Tz k r z : ℂ)) • z := (add_sub_cancel_right _ _).symm
    have hu2z : u2 k r z z' a₀ g - (zetaL k r z z' (Fin.last r) g / (Tz k r z : ℂ)) • z = (a₀⁻¹ * g) *ᵥ z' :=
      add_sub_cancel_right _ _
    unfold af
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hμz, Matrix.mulVec_sub, Matrix.mulVec_smul, hTu, hTz,
      hu2z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hd0]
  refine ⟨⟨hafU, hafe, hafz⟩, ⟨mul_mem_UH_of_mem_of_mem hYU hg'.1, fun a => ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold bf
    rw [← Matrix.mulVec_mulVec, (hg'.2 a a.isLt).1, hYfix _ (hXe a).1]
  · unfold bf
    rw [← Matrix.mulVec_mulVec, (hg'.2 a a.isLt).2, hYfix _ (hXe a).2]
  · show (Hpk k r * (af k r z z' μsec a₀ g * muZ k r μsec (zetaL k r z z' (Fin.last r) g))ᴴ * Hpk k r * g) *ᵥ z' = z'
    rw [← Matrix.mulVec_mulVec, ← hgz, Matrix.mulVec_mulVec, hXi.1, Matrix.one_mulVec]
  · unfold bf
    rw [← Matrix.mul_assoc, hXi.2, Matrix.one_mul]
end Formalism.FourierDecayAlt.P.NFRadRedLocSec
