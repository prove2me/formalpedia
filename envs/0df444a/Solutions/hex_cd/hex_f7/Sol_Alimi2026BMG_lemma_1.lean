-- Prove2me | solution 1 for Alimi2026BMG.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:49:55.158891+00:00
-- url     : https://prove2.me/submissions/d8074b7d-0047-4dd5-a61e-3ed4e2de8bfb

import Mathlib
import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs

namespace P1AL
open Alimi2026BMG Finset

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

def sT (G : BMG A L) (l : L) (T : Finset A) : A → L := fun a => if a ∈ T then l else G.home

def cB (G : BMG A L) (T : Finset A) : ℕ := (T.filter (fun a => G.isBaker a = true)).card
def cM (G : BMG A L) (T : Finset A) : ℕ := (T.filter (fun a => G.isBaker a = false)).card

noncomputable def rat (x y : ℕ) (b : Bool) : ℝ := if b = true then (y : ℝ) / x else (x : ℝ) / y

lemma nB_sT (G : BMG A L) {l : L} (hl : l ≠ G.home) (T : Finset A) :
    nB G (sT G l T) l = cB G T := by
  unfold nB cB; congr 1; ext b
  by_cases hb : b ∈ T <;> simp [sT, hb, Ne.symm hl]

lemma nM_sT (G : BMG A L) {l : L} (hl : l ≠ G.home) (T : Finset A) :
    nM G (sT G l T) l = cM G T := by
  unfold nM cM; congr 1; ext b
  by_cases hb : b ∈ T <;> simp [sT, hb, Ne.symm hl]

lemma util_in (G : BMG A L) {l : L} (hl : l ≠ G.home) (T : Finset A) {a : A} (ha : a ∈ T) :
    util G (sT G l T) a = rat (cB G T) (cM G T) (G.isBaker a) - G.p a l := by
  have hs : sT G l T a = l := by simp [sT, ha]
  unfold util
  rw [hs, if_neg hl, nB_sT G hl, nM_sT G hl]
  unfold rat
  cases G.isBaker a <;> simp

lemma util_out (G : BMG A L) (hG : ValidCosts G) (l : L) (T : Finset A) {a : A} (ha : a ∉ T) :
    util G (sT G l T) a = 0 := by
  have hs : sT G l T a = G.home := by simp [sT, ha]
  unfold util; rw [if_pos hs, hG.2 a]; simp

lemma util_home (G : BMG A L) (hG : ValidCosts G) (s : A → L) (a : A) :
    util G (Function.update s a G.home) a = 0 := by
  unfold util; simp [hG.2 a]

lemma util_other (G : BMG A L) (hG : ValidCosts G) {l : L} (T : Finset A) (a : A) {l' : L}
    (h1 : l' ≠ l) (h2 : l' ≠ G.home) :
    util G (Function.update (sT G l T) a l') a ≤ 0 := by
  have hoth : ∀ b, b ≠ a → Function.update (sT G l T) a l' b ≠ l' := by
    intro b hb
    rw [Function.update_of_ne hb]
    unfold sT; split_ifs
    · exact Ne.symm h1
    · exact Ne.symm h2
  have hp := hG.1 a l'
  unfold util
  rw [Function.update_self, if_neg h2]
  split_ifs with hba
  · have : nM G (Function.update (sT G l T) a l') l' = 0 := by
      unfold nM
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb1, hb2⟩
      by_cases hab : b = a
      · subst hab; rw [hba] at hb1; exact Bool.noConfusion hb1
      · exact hoth b hab hb2
    rw [this]; simp; linarith
  · have : nB G (Function.update (sT G l T) a l') l' = 0 := by
      unfold nB
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨hb1, hb2⟩
      by_cases hab : b = a
      · subst hab; exact hba hb1
      · exact hoth b hab hb2
    rw [this]; simp; linarith

lemma cB_insert (G : BMG A L) (T : Finset A) {a : A} (ha : a ∉ T) :
    cB G (insert a T) = cB G T + if G.isBaker a = true then 1 else 0 := by
  unfold cB; rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp

lemma cM_insert (G : BMG A L) (T : Finset A) {a : A} (ha : a ∉ T) :
    cM G (insert a T) = cM G T + if G.isBaker a = false then 1 else 0 := by
  unfold cM; rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp

def Stay (G : BMG A L) (l : L) (T : Finset A) : Prop :=
  ∀ a ∈ T, 0 ≤ rat (cB G T) (cM G T) (G.isBaker a) - G.p a l

end P1AL

open Alimi2026BMG Finset P1AL in
theorem solution {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G)
    (hne : ∃ s : A → L, IsPNE G s ∧ ∃ a, s a ≠ G.home) :
    ∃ l : L, l ≠ G.home ∧ ∃ s : A → L, IsPNE G s ∧ (∃ a, s a = l) ∧
      (∀ a, s a = l ∨ s a = G.home) ∧
      ∀ a a', G.isBaker a = G.isBaker a' → s a' = l → s a = G.home → G.p a' l ≤ G.p a l := by
  classical
  obtain ⟨s0, hs0, a0, ha0⟩ := hne
  set l := s0 a0 with hldef
  have hl : l ≠ G.home := ha0
  -- starting set
  set T0 := Finset.univ.filter (fun a => s0 a = l) with hT0
  have hT0ne : T0.Nonempty := ⟨a0, by simp [hT0, hldef]⟩
  have hcB0 : nB G s0 l = cB G T0 := by
    unfold nB cB; rw [hT0, Finset.filter_filter]; congr 1; ext b; simp [and_comm]
  have hcM0 : nM G s0 l = cM G T0 := by
    unfold nM cM; rw [hT0, Finset.filter_filter]; congr 1; ext b; simp [and_comm]
  have hT0stay : Stay G l T0 := by
    intro a ha
    have hsa : s0 a = l := by simpa [hT0] using ha
    have h1 := hs0 a G.home
    rw [util_home G hG] at h1
    have : util G s0 a = rat (cB G T0) (cM G T0) (G.isBaker a) - G.p a l := by
      unfold util; rw [hsa, if_neg hl, hcB0, hcM0]; unfold rat; cases G.isBaker a <;> simp
    linarith
  -- the family of admissible sets
  set F := (Finset.univ : Finset (Finset A)).filter (fun T => T.Nonempty ∧ Stay G l T) with hF
  have hT0F : T0 ∈ F := by simp [hF, hT0ne, hT0stay]
  set mc := F.sup Finset.card with hmc
  set F' := F.filter (fun T => T.card = mc) with hF'
  have hF'ne : F'.Nonempty := by
    obtain ⟨T, hT, he⟩ := Finset.exists_mem_eq_sup F ⟨T0, hT0F⟩ Finset.card
    exact ⟨T, by simp [hF', hT, ← he, hmc]⟩
  obtain ⟨T, hTF', hTmin⟩ := Finset.exists_min_image F' (fun T => ∑ b ∈ T, G.p b l) hF'ne
  have hTF : T ∈ F := (Finset.mem_filter.mp hTF').1
  have hTc : T.card = mc := (Finset.mem_filter.mp hTF').2
  have hTne : T.Nonempty := (by simpa [hF] using hTF : T.Nonempty ∧ Stay G l T).1
  have hTst : Stay G l T := (by simpa [hF] using hTF : T.Nonempty ∧ Stay G l T).2
  have hmax : ∀ T' ∈ F, T'.card ≤ T.card := fun T' h => hTc ▸ Finset.le_sup (f := Finset.card) h
  -- sortedness via swapping
  have hsort : ∀ a a', G.isBaker a = G.isBaker a' → a' ∈ T → a ∉ T → G.p a' l ≤ G.p a l := by
    intro a a' hty ha' ha
    by_contra hlt; push_neg at hlt
    set T' := insert a (T.erase a') with hT'
    have hna : a ∉ T.erase a' := fun h => ha (Finset.mem_of_mem_erase h)
    have hna' : a' ∉ T.erase a' := Finset.notMem_erase a' T
    have hTe : T = insert a' (T.erase a') := (Finset.insert_erase ha').symm
    have ecB : cB G T' = cB G T := by
      rw [hT', cB_insert G _ hna]; conv_rhs => rw [hTe, cB_insert G _ hna']
      rw [hty]
    have ecM : cM G T' = cM G T := by
      rw [hT', cM_insert G _ hna]; conv_rhs => rw [hTe, cM_insert G _ hna']
      rw [hty]
    have hT'F : T' ∈ F := by
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
      intro b hb
      rw [ecB, ecM]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · have := hTst a' ha'; rw [hty]; linarith
      · exact hTst b (Finset.mem_of_mem_erase hb)
    have hcard : T'.card = mc := by
      rw [hT', Finset.card_insert_of_notMem hna, Finset.card_erase_of_mem ha', ← hTc]
      have := Finset.card_pos.mpr ⟨a', ha'⟩; omega
    have hcost := hTmin T' (by simp [hF', hT'F, hcard])
    rw [hT', Finset.sum_insert hna] at hcost
    have := Finset.add_sum_erase T (fun b => G.p b l) ha'
    linarith
  -- the profile
  refine ⟨l, hl, sT G l T, ?_, ?_, ?_, ?_⟩
  · intro a l'
    have hcur : 0 ≤ util G (sT G l T) a := by
      by_cases ha : a ∈ T
      · rw [util_in G hl T ha]; exact hTst a ha
      · rw [util_out G hG l T ha]
    by_cases h1 : l' = G.home
    · rw [h1, util_home G hG]; exact hcur
    by_cases h2 : l' = l
    · subst h2
      by_cases ha : a ∈ T
      · have : Function.update (sT G l T) a l = sT G l T := by
          funext b; by_cases hb : b = a
          · subst hb; simp [sT, ha]
          · rw [Function.update_of_ne hb]
        rw [this]
      · have hup : Function.update (sT G l T) a l = sT G l (insert a T) := by
          funext b; by_cases hb : b = a
          · subst hb; simp [sT]
          · rw [Function.update_of_ne hb]; simp [sT, hb]
        rw [hup, util_in G hl _ (Finset.mem_insert_self a T), util_out G hG l T ha]
        by_contra hpos; push_neg at hpos
        have hF2 : insert a T ∈ F := by
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
          intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact hpos.le
          · have hst := hTst b hbT
            rw [cB_insert G T ha, cM_insert G T ha]
            rw [cB_insert G T ha, cM_insert G T ha] at hpos
            by_cases hty : G.isBaker b = G.isBaker a
            · have := hsort a b hty.symm hbT ha
              rw [hty]; linarith
            · have hcBn : (0:ℝ) ≤ cB G T := Nat.cast_nonneg _
              have hcMn : (0:ℝ) ≤ cM G T := Nat.cast_nonneg _
              revert hst hty
              unfold rat
              cases hb' : G.isBaker b <;> cases ha' : G.isBaker a <;> simp
              · intro hst
                have : (cB G T : ℝ) / cM G T ≤ ((cB G T : ℝ) + 1) / cM G T :=
                  div_le_div_of_nonneg_right (by linarith) hcMn
                linarith
              · intro hst
                have : (cM G T : ℝ) / cB G T ≤ ((cM G T : ℝ) + 1) / cB G T :=
                  div_le_div_of_nonneg_right (by linarith) hcBn
                linarith
        have := hmax _ hF2
        rw [Finset.card_insert_of_notMem ha] at this
        omega
    · exact (util_other G hG T a h2 h1).trans hcur
  · obtain ⟨a, ha⟩ := hTne; exact ⟨a, by simp [sT, ha]⟩
  · intro a; unfold sT; split_ifs <;> simp
  · intro a a' hty ha' ha
    have ha'T : a' ∈ T := by
      by_contra h; simp [sT, h] at ha'; exact hl ha'.symm
    have haT : a ∉ T := by
      intro h; simp [sT, h] at ha; exact hl ha
    exact hsort a a' hty ha'T haT
