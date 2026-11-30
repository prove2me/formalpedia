-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_smul_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:12:27.64841+00:00
-- url     : https://prove2.me/submissions/8e42ba9b-7847-4ddc-a9c8-7404a5ed6bbb

import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable (I : Formalism.MainNotions.S.AutInst)
theorem _root_.solution (v : Fin I.n → I.E) : ∃ d : ℕ, 1 ≤ d ∧ (d : I.E) • v ∈ I.L  := by
  let N : Submodule I.E (Fin I.n → I.E) :=
    { carrier := {v | ∃ d : ℕ, 1 ≤ d ∧ (d : I.E) • v ∈ I.L}
      zero_mem' := ⟨1, le_rfl, by simp⟩
      add_mem' := by
        rintro a b ⟨d, hd, ha⟩ ⟨d', hd', hb⟩
        refine ⟨d * d', Nat.mul_pos hd hd', ?_⟩
        have e : ((d * d' : ℕ) : I.E) • (a + b) = (d' : ℕ) • ((d : I.E) • a) + (d : ℕ) • ((d' : I.E) • b) := by
          rw [← Nat.cast_smul_eq_nsmul I.E, ← Nat.cast_smul_eq_nsmul I.E, smul_smul, smul_smul, smul_add]
          push_cast
          rw [mul_comm (d : I.E) (d' : I.E)]
        rw [e]
        exact I.L.add_mem (nsmul_mem ha _) (nsmul_mem hb _)
      smul_mem' := by
        rintro c a ⟨d, hd, ha⟩
        obtain ⟨m, hm, r, hr⟩ := aux_mul c
        refine ⟨m * d, Nat.mul_pos hm hd, ?_⟩
        have e : ((m * d : ℕ) : I.E) • (c • a) = r • ((d : I.E) • a) := by
          have : r • ((d : I.E) • a) = (algebraMap (𝓞 I.E) I.E r) • ((d : I.E) • a) :=
            (algebraMap_smul I.E r _).symm
          rw [this, hr, smul_smul, smul_smul]
          congr 1
          push_cast
          ring
        rw [e]
        exact I.L.smul_mem r ha }
  have sub : (I.L : Set (Fin I.n → I.E)) ⊆ N := fun x hx => ⟨1, le_rfl, by simpa using hx⟩
  have : Submodule.span I.E (I.L : Set (Fin I.n → I.E)) ≤ N := Submodule.span_le.mpr sub
  rw [I.L_span] at this
  exact this (Submodule.mem_top : v ∈ ⊤)

