-- Prove2me | solution 1 for GlobalTheory.SymLevelMul.lamGBS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:54:45.76649+00:00
-- url     : https://prove2.me/submissions/683c36a6-c2a5-4f6e-9e0f-69786a65a99a

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_59.hex_03.Thm_GlobalTheory_SymLevelMul_superdiag
import Theorems.hex_b3.hex_0b.Thm_GlobalTheory_SymLevelMul_block
import Theorems.hex_d3.hex_28.Thm_GlobalTheory_SymLevelMul_unitV_mul
import Theorems.hex_66.hex_bf.Thm_GlobalTheory_SymLevelMul_entB_mul
import Theorems.hex_2b.hex_0d.Thm_GlobalTheory_SymLevelMul_entB_col
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_SymLevelMul_entB_blk
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_ec.hex_35.Thm_GlobalTheory_LastSteps_entB_int
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_b6.hex_9f.Thm_GlobalTheory_QNormal_intAt_sum
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_4f.hex_3f.Thm_GlobalTheory_SymLevelInv_intAt_sum
import Theorems.hex_9f.hex_4d.Thm_GlobalTheory_SymLevelInv_reduction_det
import Theorems.hex_06.hex_10.Thm_GlobalTheory_SymLevelInv_superdiag
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_8f.hex_3d.Thm_P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.SymLevelMul
theorem _root_.solution {K : Type} [Field K] (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {k₀ rS r t j n c : ℕ} (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hn : r + j * t ≤ n + c)
    {g g' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JGsym P (qOf P) k₀ rS r t n c)
    (hg' : g' ∈ JGsym P (qOf P) k₀ rS r t n c) :
    lamGBS (qOf P) ψ₀ χ k₀ r t j n c (g * g').toLinearMap =
      lamGBS (qOf P) ψ₀ χ k₀ r t j n c g.toLinearMap * lamGBS (qOf P) ψ₀ χ k₀ r t j n c g'.toLinearMap := by
  have hq : qOf P ≠ 0 := fun h => GlobalTheory.Proof.NormalFormAtPrime.qOf_ne_zero P (by rw [h, Nat.cast_zero])
  have hP : ((qOf P : ℕ) : 𝓞 E) ∈ P.asIdeal := Ideal.absNorm_mem _
  have hrn : r ≤ n + c := le_trans (Nat.le_add_right _ _) hn
  have hint : ∀ g ∈ JGsym P (qOf P) k₀ rS r t n c, ∀ p p',
      IntAt P (entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap p p') :=
    fun g hg => GlobalTheory.LastSteps.entB_int k₀ fun y hy => (hg.1 y).2 hy
  have iA := hint g hg
  have iB := hint g' hg'
  have iC := hint _ (mul_mem hg hg')
  have cA := entB_col hq hP hk hr hrn hg
  have cB := entB_col hq hP hk hr hrn hg'
  have bA := entB_blk hq hP hk hr hg
  have bB := entB_blk hq hP hk hr hg'
  have hm := entB_mul hq hk g g'
  unfold lamGBS
  generalize entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) (g * g').toLinearMap = C at *
  generalize entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap = A at *
  generalize entB (qOf P) k₀ c n c n (fun i => i + 1) (fun i => i + 1) g'.toLinearMap = B at *
  have hred : ∀ p p', redP P (C p p') = ∑ l ∈ Finset.range (n + c), redP P (A p l) * redP P (B l p') := by
    intro p p'
    rw [hm, SymLevelInv.reduction_sum₂ P _ _ fun l _ => (iA p l).mul (iB l p')]
    exact Finset.sum_congr rfl fun l _ => reduction_mul (iA p l) (iB l p')
  have hsd : ∀ p, p + 1 < r → p + 1 ≠ k₀ →
      redP P (C p (p + 1)) = redP P (A p (p + 1)) + redP P (B p (p + 1)) := fun p hp hp' =>
    (hred _ _).trans (superdiag hr hrn (fun a b => redP P (A a b)) (fun a b => redP P (B a b)) cA cB p hp hp')
  have hs : ∀ M : ℕ → ℕ → E, (∀ p p', IntAt P (M p p')) →
      redP P (∑ i ∈ Finset.range (k₀ - 1), M i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), M (k₀ + i) (k₀ + i + 1)) =
      ∑ i ∈ Finset.range (k₀ - 1), redP P (M i (i + 1)) +
        ∑ i ∈ Finset.range (r - k₀ - 1), redP P (M (k₀ + i) (k₀ + i + 1)) := fun M hM => by
    rw [reduction_add (SymLevelInv.intAt_sum P _ _ fun _ _ => hM _ _) (SymLevelInv.intAt_sum P _ _ fun _ _ => hM _ _),
      SymLevelInv.reduction_sum₂ P _ _ fun _ _ => hM _ _, SymLevelInv.reduction_sum₂ P _ _ fun _ _ => hM _ _]
  have hd : ∀ M : ℕ → ℕ → E, (∀ p p', IntAt P (M p p')) → ∀ a,
      redP P (Matrix.det (Matrix.of fun s s' : Fin t => M (a + s.1) (a + s'.1))) =
      Matrix.det (Matrix.of fun s s' : Fin t => redP P (M (a + s.1) (a + s'.1))) := fun M hM a =>
    SymLevelInv.reduction_det P _ fun _ _ => hM _ _
  unfold lamGvS
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← Finset.prod_mul_distrib, hs A iA, hs B iB, hs C iC,
    add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · congr 2
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hsd _ (by omega) (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hsd _ (by omega) (by omega)
  · refine Finset.prod_congr rfl fun i hi => unitV_mul _ ?_
    rw [Finset.mem_range] at hi
    have hi' : r + i * t + t ≤ n + c := by
      have : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
      rw [add_mul, one_mul] at this
      omega
    rw [hd A iA, hd B iB, hd C iC]
    refine block hi' (fun a b => redP P (A a b)) (fun a b => redP P (B a b)) (fun a b => redP P (C a b))
      (bA i) ?_ hred
    have h := bB (i + 1)
    rwa [add_mul, one_mul, ← add_assoc] at h
end GlobalTheory.SymLevelMul
