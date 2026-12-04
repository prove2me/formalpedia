-- Prove2me | solution 1 for VHC.YoungControl.add_graph_reduction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:12:31.696428+00:00
-- url     : https://prove2.me/submissions/604d7a00-900f-4f46-8980-ece13cf6b561
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_04.hex_98.Thm_VHC_YoungControl_gateInstance_correct
import Theorems.hex_da.hex_84.Thm_VHC_YoungControl_gate_encoding_polytime
import Theorems.hex_fb.hex_a6.Thm_VHC_YoungControl_independent_add_to_young
import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans

open VHC VHC.YoungControl

private class UniqueCode (α : Type) [Code α] : Prop where
  cancel (a b : α) (u v : List Sym) :
    Code.code a ++ u = Code.code b ++ v → a = b ∧ u = v

private instance : UniqueCode ℕ where
  cancel a := by
    induction a with
    | zero =>
      intro b u v
      cases b with
      | zero => simp [Code.code]
      | succ b => simp [Code.code, List.replicate_succ]
    | succ a ih =>
      intro b u v
      cases b with
      | zero => simp [Code.code, List.replicate_succ]
      | succ b =>
        intro h
        have hc : Code.code a ++ u = Code.code b ++ v := (List.cons.inj h).2
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hc
        exact ⟨rfl, rfl⟩

private instance {α : Type} [Code α] [UniqueCode α] : UniqueCode (List α) where
  cancel a := by
    induction a with
    | nil =>
      intro b u v; cases b <;> simp [Code.code]
    | cons a l ih =>
      intro b u v
      cases b with
      | nil => simp [Code.code]
      | cons b r =>
        intro h
        have hc : Code.code a ++ (Code.code l ++ u) = Code.code b ++ (Code.code r ++ v) := by
          simpa [Code.code, List.append_assoc, List.flatMap_def] using (List.cons.inj h).2
        obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ hc
        obtain ⟨rfl, rfl⟩ := ih _ _ _ hr
        exact ⟨rfl, rfl⟩

private instance {α β : Type} [Code α] [Code β] [UniqueCode α] [UniqueCode β] :
    UniqueCode (α × β) where
  cancel := by
    rintro ⟨a,b⟩ ⟨c,d⟩ u v h
    change (Code.code a ++ Code.code b) ++ u = (Code.code c ++ Code.code d) ++ v at h
    simp only [List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := UniqueCode.cancel _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := UniqueCode.cancel _ _ _ _ hr
    exact ⟨rfl, rfl⟩

private theorem code_inj {α : Type} [Code α] [UniqueCode α] {u v : α}
    (h : Code.code u = Code.code v) : u = v :=
  (UniqueCode.cancel u v [] [] (by simpa using h)).1

private theorem word_gate {f : List Sym → List Sym}
    (hf : ∀ x : MemberAddInput, f (Code.code x) = Code.code (gateInstance x))
    (hb : ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = []) (w : List Sym) :
    w ∈ langOf VCMemberAdd ↔ f w ∈ langOf ISMemberAdd := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨gateInstance x,(gateInstance_correct x).mp hx,hf x⟩
  · rintro ⟨y,hy,he⟩
    by_cases hw : ∃ x : MemberAddInput, w = Code.code x
    · obtain ⟨x,rfl⟩ := hw
      rw [hf] at he
      obtain rfl := code_inj he
      exact ⟨x,(gateInstance_correct x).mpr hy,rfl⟩
    · rw [hb _ hw] at he
      rcases y with ⟨V,U,E,k,p⟩
      have hh := congrArg List.length he
      simp [Code.code] at hh

theorem solution : CookPvsNP.PolyReducible (langOf VCMemberAdd) (langOf (CCAV true YoungWinner)) := by
  obtain ⟨f,hf,hg,hb⟩ := gate_encoding_polytime
  exact CookPvsNP.polyReducible_trans ⟨f,hf,word_gate hg hb⟩ independent_add_to_young
