-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.qmass_eq_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:09:49.695079+00:00
-- url     : https://prove2.me/submissions/2c47bab7-34a2-491b-bd0a-03dd57572db8

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_c2.hex_8a.Thm_GlobalTheory_LKCount_MassChange_fib_sum_q
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_31.hex_28.Thm_Formalism_L2_SG_Pf_StabilizerMassQuotient_card_stab_of_orbitRel
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {Γ : Type*} [Group Γ]
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution {A B : Type*} [MulAction Γ A] [MulAction Γ B] (f : A → B)
    (hf : ∀ (g : Γ) (a : A), f (g • a) = g • f a) (N : ℕ) (hN0 : N ≠ 0)
    (hfin : ∀ b, Finite {a : A // f a = b}) (hN : ∀ b, Nat.card {a : A // f a = b} = N)
    (hS : ∀ b : B, Finite (MulAction.stabilizer Γ b)) :
    qmass Γ A = N * qmass Γ B := by
  have hSA : ∀ a : A, Finite (MulAction.stabilizer Γ a) := by
    intro a
    letI := fibAct f hf (f a)
    haveI := hS (f a)
    exact Finite.of_equiv _ (stabEquiv f hf (f a) ⟨a, rfl⟩)
  have hposA : ∀ a : A, ((Nat.card (MulAction.stabilizer Γ a) : ℕ) : ℚ)⁻¹ ≠ 0 := fun a => by
    haveI := hSA a
    exact inv_ne_zero (by exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer Γ a)).ne')
  have hposB : ∀ b : B, ((Nat.card (MulAction.stabilizer Γ b) : ℕ) : ℚ)⁻¹ ≠ 0 := fun b => by
    haveI := hS b
    exact inv_ne_zero (by exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer Γ b)).ne')
  have hqfin : ∀ oB, Finite ↥(qmap f hf ⁻¹' {oB}) := by
    intro oB
    letI := fibAct f hf oB.out
    haveI := hfin oB.out
    exact Finite.of_equiv _ (orbEquiv f hf oB)
  have hqsurj : Function.Surjective (qmap f hf) := by
    intro oB
    have hne : Nonempty {a : A // f a = oB.out} := by
      haveI := hfin oB.out
      have : 0 < Nat.card {a : A // f a = oB.out} := by rw [hN]; exact Nat.pos_of_ne_zero hN0
      exact (Nat.card_pos_iff.1 this).1
    obtain ⟨⟨a, ha⟩⟩ := hne
    exact ⟨Quotient.mk _ a, by rw [qmap_mk, ha]; exact Quotient.out_eq oB⟩
  unfold qmass
  by_cases hB : Finite (Quotient (MulAction.orbitRel Γ B))
  · haveI := hB
    haveI : Finite (Quotient (MulAction.orbitRel Γ A)) :=
      Finite.of_surjective (fun p : Σ oB, ↥(qmap f hf ⁻¹' {oB}) => p.2.1)
        (fun x => ⟨⟨qmap f hf x, x, rfl⟩, rfl⟩)
    letI := Fintype.ofFinite (Quotient (MulAction.orbitRel Γ B))
    letI := Fintype.ofFinite (Quotient (MulAction.orbitRel Γ A))
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
      ← Fintype.sum_fiberwise (qmap f hf)]
    refine Finset.sum_congr rfl fun oB _ => ?_
    letI := fibAct f hf oB.out
    haveI := hS oB.out
    haveI := hfin oB.out
    letI := Fintype.ofFinite
      (Quotient (MulAction.orbitRel (MulAction.stabilizer Γ oB.out) {a : A // f a = oB.out}))
    have hc : ∀ O, Nat.card (MulAction.stabilizer Γ
        ((orbEquiv f hf oB O) : Quotient (MulAction.orbitRel Γ A)).out) =
        Nat.card (MulAction.stabilizer (MulAction.stabilizer Γ oB.out) O.out) := by
      intro O
      rw [Nat.card_congr (stabEquiv f hf oB.out O.out)]
      apply card_stab_of_orbitRel
      have e1 : ((orbEquiv f hf oB (Quotient.mk _ O.out)) : Quotient (MulAction.orbitRel Γ A)) =
          Quotient.mk _ O.out.1 := rfl
      rw [Quotient.out_eq] at e1
      rw [e1]
      exact Quotient.mk_out (s := MulAction.orbitRel Γ A) O.out.1
    let e : Quotient (MulAction.orbitRel (MulAction.stabilizer Γ oB.out) {a : A // f a = oB.out}) ≃
        {x : Quotient (MulAction.orbitRel Γ A) // qmap f hf x = oB} :=
      (orbEquiv f hf oB).trans (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [← Fintype.sum_equiv e (fun O => ((Nat.card (MulAction.stabilizer (MulAction.stabilizer Γ oB.out) O.out) : ℕ) : ℚ)⁻¹)
      _ (fun O => by rw [← hc O]; rfl)]
    rw [fib_sum_q, hN, div_eq_mul_inv]
  · have hA : ¬ Finite (Quotient (MulAction.orbitRel Γ A)) := fun h => hB (Finite.of_surjective _ hqsurj)
    have iA : (Function.support fun o : Quotient (MulAction.orbitRel Γ A) =>
        ((Nat.card (MulAction.stabilizer Γ o.out) : ℕ) : ℚ)⁻¹).Infinite :=
      Set.Infinite.mono (fun o _ => hposA o.out) (Set.infinite_univ_iff.2 (not_finite_iff_infinite.1 hA))
    have iB : (Function.support fun o : Quotient (MulAction.orbitRel Γ B) =>
        ((Nat.card (MulAction.stabilizer Γ o.out) : ℕ) : ℚ)⁻¹).Infinite :=
      Set.Infinite.mono (fun o _ => hposB o.out) (Set.infinite_univ_iff.2 (not_finite_iff_infinite.1 hB))
    rw [finsum_of_infinite_support iA, finsum_of_infinite_support iB, mul_zero]
end GlobalTheory.LKCount.MassChange
