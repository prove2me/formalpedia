-- Prove2me | solution 1 for VHC.kemenyPrime_ccav
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:14:53.008995+00:00
-- url     : https://prove2.me/submissions/4f1083a7-064d-4c96-81a7-f533bed8abb6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans
import Theorems.hex_1c.hex_e6.Thm_VHC_vc_member_add
import Theorems.hex_af.hex_a9.Thm_VHC_KemP_kp_correct
import Theorems.hex_9a.hex_5d.Thm_VHC_KemP_kpInst_polytime
import Theorems.hex_32.hex_6f.Thm_VHC_kemenyPrime_ccav_sigma2

namespace VHC.KemPSketch
open VHC

/-- Codes are prefix-free. -/
def PF (α : Type) [Code α] : Prop :=
  ∀ (a b : α) (s t : List Sym), Code.code a ++ s = Code.code b ++ t → a = b ∧ s = t

lemma pf_nat : PF ℕ := by
  intro a b s t h
  change (List.replicate a Sym.one ++ [Sym.stop]) ++ s =
    (List.replicate b Sym.one ++ [Sym.stop]) ++ t at h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih b h
      exact ⟨by rw [h1], h2⟩

lemma pf_list {α : Type} [Code α] (hα : PF α) : PF (List α) := by
  intro a b s t h
  change (a.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s =
    (b.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ t at h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h1⟩ := hα x y _ _ h
      obtain ⟨rfl, h2⟩ := ih b (by simpa using h1)
      exact ⟨rfl, h2⟩

lemma pf_prod {α β : Type} [Code α] [Code β] (hα : PF α) (hβ : PF β) : PF (α × β) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ s t h
  change (Code.code a₁ ++ Code.code a₂) ++ s = (Code.code b₁ ++ Code.code b₂) ++ t at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := hα _ _ _ _ h
  obtain ⟨rfl, h2⟩ := hβ _ _ _ _ h1
  exact ⟨rfl, h2⟩

abbrev VInst := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ

lemma pf_inst : PF VInst :=
  pf_prod (pf_list pf_nat) (pf_prod (pf_list pf_nat)
    (pf_prod (pf_list (pf_prod pf_nat pf_nat)) (pf_prod pf_nat pf_nat)))

lemma code_inj {a b : VInst} (h : Code.code a = Code.code b) : a = b :=
  (pf_inst a b [] [] (by simpa using h)).1

lemma code_ne_nil (a : VInst) : Code.code a ≠ [] := by
  obtain ⟨V, _⟩ := a
  change (V.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ _ ≠ []
  simp

abbrev CInst := List ℕ × List (List ℕ) × List (List ℕ) × ℕ × ℕ

lemma pf_cinst : PF CInst :=
  pf_prod (pf_list pf_nat) (pf_prod (pf_list (pf_list pf_nat))
    (pf_prod (pf_list (pf_list pf_nat)) (pf_prod pf_nat pf_nat)))

lemma ccode_inj {a b : CInst} (h : Code.code a = Code.code b) : a = b :=
  (pf_cinst a b [] [] (by simpa using h)).1

lemma ccode_ne_nil (a : CInst) : Code.code a ≠ [] := by
  obtain ⟨V, _⟩ := a
  change (V.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ _ ≠ []
  simp

end VHC.KemPSketch

open VHC VHC.KemPSketch in
theorem solution : VHC.Sigma2PQ (VHC.CCAV false VHC.KemenyWinner) := by
  obtain ⟨f, hf, henc, hnon⟩ := VHC.KemP.kpInst_polytime
  refine ⟨VHC.kemenyPrime_ccav_sigma2,
    CookPvsNP.polyReducible_trans VHC.vc_member_add.2 ⟨f, hf, fun s => ?_⟩⟩
  by_cases hs : ∃ x : VInst, s = Code.code x
  · obtain ⟨x, rfl⟩ := hs
    rw [henc]
    constructor
    · rintro ⟨y, hy, he⟩
      have := code_inj he
      subst this
      exact ⟨_, (VHC.KemP.kp_correct _).2 hy, rfl⟩
    · rintro ⟨z, hz, he⟩
      have := ccode_inj he
      rw [← this] at hz
      exact ⟨x, (VHC.KemP.kp_correct x).1 hz, rfl⟩
  · push Not at hs
    rw [hnon s hs]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact absurd rfl (hs y)
    · rintro ⟨z, -, he⟩
      exact absurd he.symm (ccode_ne_nil z)
