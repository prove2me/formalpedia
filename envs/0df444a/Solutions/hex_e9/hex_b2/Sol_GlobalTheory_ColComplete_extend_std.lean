-- Prove2me | solution 1 for GlobalTheory.ColComplete.extend_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:59.488135+00:00
-- url     : https://prove2.me/submissions/9b53abba-9b59-4490-b516-d8b66b3d1423

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ColComplete
namespace GlobalTheory.ColComplete
theorem _root_.solution {C : Type} [Field C] (N : ℕ) :
    ∀ n m : ℕ, (h : m + n = N) → ∀ u : Fin N → (Fin N → C),
      LinearIndependent C (fun i : Fin m => u (Fin.castLE (by omega) i)) →
      ∃ g : Fin N → Fin N, LinearIndependent C
        (fun i : Fin N => if (i : ℕ) < m then u i else Pi.single (g i) (1 : C)) := by
  intro n
  induction n with
  | zero =>
    intro m hm u hu
    refine ⟨id, ?_⟩
    have : (fun i : Fin N => if (i : ℕ) < m then u i else Pi.single (id i) (1 : C)) = u := by
      funext i; rw [if_pos (by omega)]
    rw [this]
    subst hm
    simpa using hu
  | succ n ih =>
    intro m hm u hu
    have hmN : m < N := by omega
    have hW : Submodule.span C (Set.range (fun i : Fin m => u (Fin.castLE (by omega) i))) ≠ ⊤ := by
      intro h
      have h1 := finrank_span_eq_card hu
      rw [h, finrank_top] at h1
      simp at h1
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin N, Pi.single j (1:C) ∉
        Submodule.span C (Set.range (fun i : Fin m => u (Fin.castLE (by omega) i))) := by
      by_contra hc
      push_neg at hc
      apply hW
      rw [eq_top_iff, ← (Pi.basisFun C (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simpa using hc j
    let m' : Fin N := ⟨m, hmN⟩
    let u' := Function.update u m' (Pi.single j 1)
    have hu' : LinearIndependent C (fun i : Fin (m+1) => u' (Fin.castLE (by omega) i)) := by
      have : (fun i : Fin (m+1) => u' (Fin.castLE (by omega) i)) =
          Fin.snoc (fun i : Fin m => u (Fin.castLE (by omega) i)) (Pi.single j (1:C)) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · have : (Fin.castLE (by omega) (Fin.last m) : Fin N) = m' := by ext; simp [m']
          simp only [Fin.snoc_last, u', this, Function.update_self]
        · have : (Fin.castLE (by omega) (Fin.castSucc i) : Fin N) ≠ m' := by
            intro h; have := congrArg Fin.val h; simp [m'] at this; omega
          simp only [Fin.snoc_castSucc, u', Function.update_of_ne this]
          rfl
      rw [this, linearIndependent_fin_snoc]
      exact ⟨hu, hj⟩
    obtain ⟨g', hg'⟩ := ih (m+1) (by omega) u' hu'
    refine ⟨Function.update g' m' j, ?_⟩
    convert hg' using 1
    funext i
    rcases lt_trichotomy (i : ℕ) m with hi | hi | hi
    · have hne : i ≠ m' := by intro h; rw [h] at hi; simp [m'] at hi
      rw [if_pos hi, if_pos (by omega)]
      simp only [u', Function.update_of_ne hne]
    · have he : i = m' := by ext; simp [m', hi]
      rw [if_neg (by omega), if_pos (by omega)]
      subst he
      simp only [u', Function.update_self]
    · have hne : i ≠ m' := by intro h; rw [h] at hi; simp [m'] at hi
      rw [if_neg (by omega), if_neg (by omega), Function.update_of_ne hne]
end GlobalTheory.ColComplete
