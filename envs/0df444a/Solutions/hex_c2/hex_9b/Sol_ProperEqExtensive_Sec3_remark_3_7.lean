-- Prove2me | solution 1 for ProperEqExtensive.Sec3.remark_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:09:03.316067+00:00
-- url     : https://prove2.me/submissions/6732b8e0-1c32-41c5-8c9b-1eda86bb8118

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard
import Theorems.hex_19.hex_c2.Thm_ProperEqExtensive_theorem_3_3
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_4d.hex_6c.Thm_CookPvsNP_drop_polyTime

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

/-- The 3-state machine reading the first symbol: accept iff it is `false`. -/
def headTM : CookPvsNP.TM Bool where
  Q := Fin 3
  q₀ := 0
  qaccept := 1
  qreject := 2
  accept_ne_reject := by decide
  δ := fun _ s => if s = some false then (1, s, CookPvsNP.Move.right) else (2, s, CookPvsNP.Move.right)

lemma headTM_run_fix (c : CookPvsNP.Cfg Bool headTM.Q) (hc : headTM.IsHalting c) (n : ℕ) :
    headTM.run n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CookPvsNP.TM.run, Function.iterate_succ_apply', ← CookPvsNP.TM.run, ih]
    simp [CookPvsNP.TM.step, hc]

lemma headTM_step_init (w : List Bool) :
    (headTM.step (headTM.init w)).state =
      if w.head? = some false then headTM.qaccept else headTM.qreject := by
  have hnh : ¬ headTM.IsHalting (headTM.init w) := by
    simp [CookPvsNP.TM.IsHalting, CookPvsNP.TM.init, headTM]
  rw [CookPvsNP.TM.step, if_neg hnh]
  cases w with
  | nil => simp [headTM, CookPvsNP.TM.init]
  | cons a w => cases a <;> simp [headTM, CookPvsNP.TM.init]

lemma headTM_run_succ (w : List Bool) (n : ℕ) :
    headTM.run (n + 1) (headTM.init w) = headTM.step (headTM.init w) := by
  rw [CookPvsNP.TM.run, Function.iterate_succ_apply, ← CookPvsNP.TM.run]
  apply headTM_run_fix
  unfold CookPvsNP.TM.IsHalting
  rw [headTM_step_init]
  split_ifs <;> simp

lemma headLang_mem_P : {s : List Bool | s.head? = some false} ∈ CookPvsNP.P Bool := by
  refine ⟨Bool, inferInstance, Function.Embedding.refl Bool, headTM, 1, fun w => ?_, fun w => ?_⟩
  · unfold CookPvsNP.TM.HaltsWithin
    rw [pow_one, headTM_run_succ, CookPvsNP.TM.IsHalting, headTM_step_init]
    split_ifs <;> simp
  · have hmap : w.map (Function.Embedding.refl Bool) = w := by
      rw [show ((Function.Embedding.refl Bool : Bool → Bool)) = id from rfl, List.map_id]
    simp only [Set.mem_setOf_eq, hmap]
    constructor
    · intro h
      refine ⟨1, ?_⟩
      rw [headTM_run_succ, headTM_step_init, if_pos h]
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        simp [CookPvsNP.TM.run, CookPvsNP.TM.init, headTM] at hn
      | succ n =>
        rw [headTM_run_succ, headTM_step_init] at hn
        by_contra h
        rw [if_neg h] at hn
        exact headTM.accept_ne_reject hn.symm

lemma encRat_zero_tail : (encRat (0 : ℚ)).drop 1 = false :: encNat 1 := by
  simp [encRat, encInt, encNat]

lemma encRat_one_tail : ((encRat (1 : ℚ)).drop 1).head? = some true := by
  simp [encRat, encInt, encNat]

theorem remark_3_7'
    (hA : ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : PolyInst, I.Valid → ∀ V0 : Finset (Fin I.n1 → ℝ),
        (V0 : Set (Fin I.n1 → ℝ)) = Set.extremePoints ℝ I.X →
        ∃ (y : ℚ) (x : Fin I.n1 → ℚ), A I.enc = encRat y ++ encRatVec x ∧
          (I.game V0).IsProperEqPoint (I.profile (ratVec x) (y : ℝ))) :
    ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], CookPvsNP.NP Sym ⊆ CookPvsNP.P Sym := by
  obtain ⟨A, hApoly, hAspec⟩ := hA
  intro Sym _ _ L hL
  obtain ⟨f, hfpoly, hf⟩ := theorem_3_3.1 Sym L hL
  -- the decision: second bit of A (f x) is false
  have key : ∀ (c : List Bool) (b : ℝ), (∃ I : PolyInst, c = I.enc ∧ I.P2AlwaysPlays b) →
      ∃ y : ℚ, (y : ℝ) = b ∧ ∃ x : List Bool, A c = encRat y ++ x := by
    rintro c b ⟨I, rfl, hval, V0, hV0, hall⟩
    obtain ⟨y, x, hAx, hPE⟩ := hAspec I hval V0 hV0
    exact ⟨y, hall _ hPE, _, hAx⟩
  apply CookPvsNP.mem_P_of_polyReducible L {s : List Bool | s.head? = some false} _ headLang_mem_P
  refine ⟨fun x => (A (f x)).drop 1, ?_, fun x => ?_⟩
  · have h1 := CookPvsNP.polyTimeComputable_comp f A hfpoly hApoly
    exact CookPvsNP.polyTimeComputable_comp (A ∘ f) (fun w : List Bool => w.drop 1) h1
      (CookPvsNP.drop_polyTime 1)
  · simp only [Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨y, hy, r, hr⟩ := key _ 0 ((hf x).1 hx)
      have : y = 0 := by exact_mod_cast hy
      subst this
      rw [hr, List.drop_append_of_le_length (by simp [encRat, encInt, encNat]), encRat_zero_tail]
      rfl
    · intro hx
      by_contra hn
      obtain ⟨y, hy, r, hr⟩ := key _ 1 ((hf x).2 hn)
      have : y = 1 := by exact_mod_cast hy
      subst this
      rw [hr, List.drop_append_of_le_length (by simp [encRat, encInt, encNat])] at hx
      have h2 := encRat_one_tail
      revert hx h2
      generalize (encRat (1 : ℚ)).drop 1 = l
      cases l with
      | nil => simp
      | cons a l => simp_all

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution
    (hA : ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : PolyInst, I.Valid → ∀ V0 : Finset (Fin I.n1 → ℝ),
        (V0 : Set (Fin I.n1 → ℝ)) = Set.extremePoints ℝ I.X →
        ∃ (y : ℚ) (x : Fin I.n1 → ℚ), A I.enc = encRat y ++ encRatVec x ∧
          (I.game V0).IsProperEqPoint (I.profile (ratVec x) (y : ℝ))) :
    ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], CookPvsNP.NP Sym ⊆ CookPvsNP.P Sym :=
  ProperEqExtensive.Sec3.remark_3_7' hA
