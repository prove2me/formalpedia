-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:33.101842+00:00
-- url     : https://prove2.me/submissions/f42e2f51-d545-475b-af59-0b447d382639

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
import Theorems.hex_95.hex_3d.Thm_Formalism_L2_SG_Pf_SRL_srLift_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution (m : Ideal R) [hm : m.IsMaximal] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (K : Submodule R (Fin (n + 1) → R)) (hA : ∀ i, A i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hK : ∀ v, ∃ x, v - A *ᵥ x ∈ K) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) R, (∀ j, (fun i => G i j) ∈ K) ∧ (∀ i, G i (Fin.last n) = 0) ∧
      (A + G).det ∉ m := by
  classical
  letI := Ideal.Quotient.field m
  let Ab : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⧸ m) := A.map (Ideal.Quotient.mk m)
  have hAb : ∀ i, Ab i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
    intro i
    simp only [Ab, Matrix.map_apply, hA i]
    split_ifs <;> simp
  have hKb : ∀ v, ∃ x, v - Ab *ᵥ x ∈ Kbar m K := by
    intro v
    obtain ⟨w, rfl⟩ : ∃ w : Fin (n + 1) → R, redV m w = v :=
      ⟨fun i => (Ideal.Quotient.mk_surjective (v i)).choose,
        funext fun i => (Ideal.Quotient.mk_surjective (v i)).choose_spec⟩
    obtain ⟨x, hx⟩ := hK w
    refine ⟨redV m x, ?_⟩
    show _ ∈ redV m '' (K : Set (Fin (n + 1) → R))
    refine ⟨w - A *ᵥ x, hx, ?_⟩
    funext i
    simp [redV, Ab, Matrix.mulVec, dotProduct, map_sum]
  obtain ⟨Hb, hHcol, hHlast, hdet⟩ := srLift_field Ab (Kbar m K) hAb hKb
  have hlift : ∀ j, ∃ g : Fin (n + 1) → R, g ∈ K ∧ redV m g = fun i => Hb i j := by
    intro j
    obtain ⟨g, hg, hge⟩ := hHcol j
    exact ⟨g, hg, hge⟩
  choose g hgK hgr using hlift
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => if j = Fin.last n then 0 else g j i
  refine ⟨G, fun j => ?_, fun i => by simp [G], ?_⟩
  · by_cases hj : j = Fin.last n
    · simp only [G, hj, if_true]
      exact K.zero_mem
    · simp only [G, hj, if_false]
      exact hgK j
  · intro hmem
    apply hdet
    have e : Ideal.Quotient.mk m (A + G).det = (Ab + Hb).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, map_add, Ab]
      congr 1
      by_cases hj : j = Fin.last n
      · subst hj
        rw [hHlast i, show G i (Fin.last n) = 0 from if_pos rfl, map_zero]
      · rw [show G i j = g j i from if_neg hj]
        exact congrFun (hgr j) i
    calc (Ab + Hb).det = Ideal.Quotient.mk m (A + G).det := e.symm
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
end Formalism.L2.SG.Pf.SRL
