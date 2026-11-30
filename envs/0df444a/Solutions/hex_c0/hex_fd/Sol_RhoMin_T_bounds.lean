-- Prove2me | solution 1 for RhoMin.T_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T13:28:50.22308+00:00
-- url     : https://prove2.me/submissions/da469e00-97b6-4705-ac0f-11b096f84b96

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_3c.hex_42.Thm_RhoMin_chain2_bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Nat.Log

namespace RhoMin

namespace Pieces

theorem offs_zero (P : Pieces) : P.offs 0 = P.p := by simp [offs]

theorem offs_succ (P : Pieces) (j : ℕ) : P.offs (j + 1) = P.offs j + P.r j + 3 := by
  simp only [offs, Finset.sum_range_succ]; omega

end Pieces

section gad
variable {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
  (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i') (g0 : g 0 = 0) (glast : g (r - 1) = r - 1)
include hr gin

theorem gadV_lt {k : ℕ} (hk : k < r + 3) : gadV r g k < r + 3 := by
  unfold gadV; split_ifs <;> try omega
  have := gin (k - 2) (by omega); omega

/-- Inverting the values at the four special places. -/
theorem gadV_eq_zero {k : ℕ} (hk : k < r + 3) : gadV r g k = 0 ↔ k = 0 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_one {k : ℕ} (hk : k < r + 3) : gadV r g k = 1 ↔ k = r + 2 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem gadV_eq_top {k : ℕ} (hk : k < r + 3) : gadV r g k = r + 2 ↔ k = 1 := by
  unfold gadV; split_ifs <;> constructor <;> intro h <;> try (first | contradiction | omega)
  have := gin (k - 2) (by omega); omega

end gad
end RhoMin

namespace RhoMin

-- the value functions agree with the list construction of `Twin` (NEST §6)

section gad2
variable {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (gin : ∀ i < r, g i < r)
  (ginj : ∀ i < r, ∀ i' < r, g i = g i' → i = i')

include hr gin ginj in
theorem gadV_inj {k k' : ℕ} (hk : k < r + 3) (hk' : k' < r + 3) (h : gadV r g k = gadV r g k') :
    k = k' := by
  by_cases h0 : k' = 0
  · subst h0; exact (gadV_eq_zero hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases h1 : k' = 1
  · subst h1; exact (gadV_eq_top hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases h2 : k' = r + 2
  · subst h2; exact (gadV_eq_one hr gin hk).1 (by rw [h]; simp [gadV])
  by_cases g0 : k = 0
  · subst g0; exact ((gadV_eq_zero hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  by_cases g1 : k = 1
  · subst g1; exact ((gadV_eq_top hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  by_cases g2 : k = r + 2
  · subst g2; exact ((gadV_eq_one hr gin hk').1 (by rw [← h]; simp [gadV])).symm
  unfold gadV at h
  rw [if_neg g0, if_neg g1, if_pos (by omega), if_neg h0, if_neg h1, if_pos (by omega)] at h
  have := ginj (k - 2) (by omega) (k' - 2) (by omega) (by omega)
  omega

end gad2

theorem gadV_par {r : ℕ} {g : ℕ → ℕ} (hr : r % 2 = 1) (hg : ∀ i, g i % 2 = i % 2) {k : ℕ}
    (hk : k < r + 3) : gadV r g k % 2 = k % 2 := by
  unfold gadV; split_ifs <;> try omega
  have := hg (k - 2); omega

theorem gadV_mid {r : ℕ} {g : ℕ → ℕ} {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ r + 1) :
    gadV r g k = g (k - 2) + 2 := by
  unfold gadV; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem BoundR.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {R R' : ℕ} (h : BoundR A S R) (hle : R ≤ R') :
    BoundR A S R' := fun l h1 h2 h3 => (h l h1 h2 h3).trans hle

theorem BoundL.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {c w L L' : ℕ} (h : BoundL A S c w L)
    (hle : L ≤ L') : BoundL A S c w L' := fun l h1 h2 h3 h4 => (h l h1 h2 h3 h4).trans hle

theorem BoundM.mono {A : ℕ → ℕ → Prop} {S : Finset ℕ} {c w M M' : ℕ} (h : BoundM A S c w M)
    (hle : M ≤ M') : BoundM A S c w M' :=
  fun l₁ l₂ a b c' d e f' g' h' i => (h l₁ l₂ a b c' d e f' g' h' i).trans hle

theorem length_le_card {l : List ℕ} {S : Finset ℕ} (hnd : l.Nodup) (h : ∀ x ∈ l, x ∈ S) :
    l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun x hx => h x (List.mem_toFinset.1 hx))
end RhoMin

namespace RhoMin

section c2
variable {a b : ℕ} {ga gb : ℕ → ℕ}

theorem c2_low {i : ℕ} (h : i < a + 3) : chain2V a ga b gb i = gadV a ga i := by
  unfold chain2V; rw [if_pos h]

theorem c2_mid {i : ℕ} (h1 : a + 3 ≤ i) (h2 : i < a + 3 + (b + 3)) :
    chain2V a ga b gb i = (a + 3) + gadV b gb (i - (a + 3)) := by
  unfold chain2V; rw [if_neg (Nat.not_lt.2 h1), if_pos h2]

theorem c2_top {i : ℕ} (h : a + 3 + (b + 3) ≤ i) : chain2V a ga b gb i = i := by
  unfold chain2V; rw [if_neg (by omega), if_neg (Nat.not_lt.2 h)]

variable (ha : a % 2 = 1) (gai : ∀ i < a, ga i < a) (hb : b % 2 = 1) (gbi : ∀ i < b, gb i < b)
include ha gai hb gbi

theorem c2_lt {i : ℕ} (hi : i < a + 3 + (b + 3)) : chain2V a ga b gb i < a + 3 + (b + 3) := by
  rcases Nat.lt_or_ge i (a + 3) with h | h
  · rw [c2_low h]; have := gadV_lt ha gai h; omega
  · rw [c2_mid h hi]; have := gadV_lt hb gbi (g := gb) (k := i - (a + 3)) (by omega); omega

theorem c2_inj (gaj : ∀ i < a, ∀ i' < a, ga i = ga i' → i = i')
    (gbj : ∀ i < b, ∀ i' < b, gb i = gb i' → i = i') {i i' : ℕ} (hi : i < a + 3 + (b + 3) + 1)
    (hi' : i' < a + 3 + (b + 3) + 1) (h : chain2V a ga b gb i = chain2V a ga b gb i') : i = i' := by
  have key : ∀ {i}, i < a + 3 + (b + 3) + 1 →
      (i < a + 3 ∧ chain2V a ga b gb i = gadV a ga i ∧ gadV a ga i < a + 3) ∨
      (a + 3 ≤ i ∧ i < a + 3 + (b + 3) ∧
        chain2V a ga b gb i = (a + 3) + gadV b gb (i - (a + 3)) ∧ gadV b gb (i - (a + 3)) < b + 3) ∨
      (i = a + 3 + (b + 3) ∧ chain2V a ga b gb i = i) := by
    intro i hi
    rcases Nat.lt_or_ge i (a + 3) with h1 | h1
    · exact Or.inl ⟨h1, c2_low h1, gadV_lt ha gai h1⟩
    rcases Nat.lt_or_ge i (a + 3 + (b + 3)) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2, c2_mid h1 h2, gadV_lt hb gbi (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by omega, c2_top h2⟩)
  rcases key hi with ⟨x1, x2, x3⟩ | ⟨x1, x0, x2, x3⟩ | ⟨x1, x2⟩ <;>
    rcases key hi' with ⟨y1, y2, y3⟩ | ⟨y1, y0, y2, y3⟩ | ⟨y1, y2⟩ <;>
    rw [x2, y2] at h <;> try omega
  · exact gadV_inj ha gai gaj x1 y1 h
  · have := gadV_inj hb gbi gbj (k := i - (a + 3)) (k' := i' - (a + 3)) (by omega) (by omega)
      (by omega)
    omega

end c2

theorem c2_par {a b : ℕ} {ga gb : ℕ → ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hga : ∀ i, ga i % 2 = i % 2) (hgb : ∀ i, gb i % 2 = i % 2) (i : ℕ) :
    chain2V a ga b gb i % 2 = i % 2 := by
  rcases Nat.lt_or_ge i (a + 3) with h1 | h1
  · rw [c2_low h1]; exact gadV_par ha hga h1
  rcases Nat.lt_or_ge i (a + 3 + (b + 3)) with h2 | h2
  · rw [c2_mid h1 h2]; have := gadV_par hb hgb (k := i - (a + 3)) (by omega); omega
  · rw [c2_top h2]

theorem sp_facts {m : ℕ} (hm : m % 2 = 0) (h2 : 2 ≤ m) :
    spA m % 2 = 1 ∧ spB m % 2 = 1 ∧ spA m + spB m = m ∧ spA m ≤ m / 2 + 1 ∧ spB m ≤ m / 2 + 1 := by
  unfold spA spB; split_ifs <;> omega

theorem T_small {r : ℕ} (h : r < 9) : T r = id := by rw [T, dif_pos h]

theorem T_big {r : ℕ} (h : ¬ r < 9) :
    T r = chain2V (spA (r - 7)) (T (spA (r - 7))) (spB (r - 7)) (T (spB (r - 7))) := by
  rw [T, dif_neg h]

/-- T(r) is an interior for every odd r. -/
theorem T_interior (r : ℕ) (hr : r % 2 = 1) :
    (∀ i < r, T r i < r) ∧ (∀ i < r, ∀ i' < r, T r i = T r i' → i = i') ∧ T r 0 = 0 ∧
    T r (r - 1) = r - 1 ∧ (∀ i, T r i % 2 = i % 2) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  by_cases h : r < 9
  · rw [T_small h]; exact ⟨fun i hi => hi, fun _ _ _ _ e => e, rfl, rfl, fun _ => rfl⟩
  obtain ⟨sa, sb, ss, la, lb⟩ := sp_facts (m := r - 7) (by omega) (by omega)
  obtain ⟨a1, a2, -, -, a5⟩ := ih _ (by omega) sa
  obtain ⟨b1, b2, -, -, b5⟩ := ih _ (by omega) sb
  rw [T_big h]
  refine ⟨fun i hi => ?_, fun i hi i' hi' e => ?_, ?_, ?_, c2_par sa sb a5 b5⟩
  · rcases Nat.lt_or_ge i (spA (r - 7) + 3 + (spB (r - 7) + 3)) with h1 | h1
    · have := c2_lt sa a1 sb b1 h1; omega
    · rw [c2_top h1]; exact hi
  · exact c2_inj sa a1 sb b1 a2 b2 (by omega) (by omega) e
  · rw [c2_low (by omega)]; simp [gadV]
  · rw [c2_top (by omega)]

section cp2
variable {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool}

theorem cp2_offs0 : (cp2 q a ga b gb eps).offs 0 = q := Pieces.offs_zero _
theorem cp2_offs1 : (cp2 q a ga b gb eps).offs 1 = q + (a + 3) := by
  rw [Pieces.offs_succ, Pieces.offs_zero]; simp [cp2]; omega
theorem cp2_offs2 : (cp2 q a ga b gb eps).offs 2 = q + (a + 3) + (b + 3) := by
  rw [Pieces.offs_succ, cp2_offs1]; simp [cp2]; omega

theorem fits_chain2 {f : ℕ → ℕ} (hq : q % 2 = 0) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (gai : ∀ i < a, ga i < a) (gbi : ∀ i < b, gb i < b)
    (gaj : ∀ i < a, ∀ i' < a, ga i = ga i' → i = i') (gbj : ∀ i < b, ∀ i' < b, gb i = gb i' → i = i')
    (ga0 : ga 0 = 0) (gb0 : gb 0 = 0) (gal : ga (a - 1) = a - 1) (gbl : gb (b - 1) = b - 1)
    (hf : ∀ i < a + 3 + (b + 3) + (if eps then 1 else 0), f (q + i) = q + chain2V a ga b gb i) :
    Fits f (cp2 q a ga b gb eps) where
  peven := hq
  rodd := by intro j _; simp only [cp2]; split_ifs <;> assumption
  gin := by intro j _; simp only [cp2]; split_ifs <;> assumption
  ginj := by intro j _; simp only [cp2]; split_ifs <;> assumption
  g0 := by intro j _; simp only [cp2]; split_ifs <;> assumption
  glast := by intro j _; simp only [cp2]; split_ifs <;> assumption
  hf := by
    intro j hj k hk
    rcases (show j = 0 ∨ j = 1 by change j < 2 at hj; omega) with rfl | rfl
    · change k < a + 3 at hk
      change f (Pieces.offs _ 0 + k) = Pieces.offs _ 0 + gadV a ga k
      rw [cp2_offs0, hf k (by omega), c2_low hk]
    · change k < b + 3 at hk
      change f (Pieces.offs _ 1 + k) = Pieces.offs _ 1 + gadV b gb k
      rw [cp2_offs1, show q + (a + 3) + k = q + (a + 3 + k) by omega, hf _ (by omega),
        c2_mid (by omega) (by omega), Nat.add_sub_cancel_left]
      omega
  heps := by
    intro he
    change eps = true at he
    change f (Pieces.offs _ 2) = Pieces.offs _ 2
    rw [cp2_offs2, show q + (a + 3) + (b + 3) = q + (a + 3 + (b + 3)) by omega,
      hf _ (by rw [he]; simp), c2_top le_rfl]

end cp2

/-- Any block of r positions: every bound ≥ r holds (used for the identity interiors I_r). -/
theorem leaf_bounds {f : ℕ → ℕ} {q r R L M : ℕ} (hR : r ≤ R) (hL : r ≤ L) (hM : r ≤ M) :
    Bnd f (Finset.Ico q (q + r)) q (q + r - 1) R L M := by
  have hc : (Finset.Ico q (q + r)).card = r := by simp
  refine ⟨fun l h1 _ h3 => ?_, fun l h1 _ h3 _ => ?_, fun l₁ l₂ h1 h2 _ _ h3 h4 hd _ _ => ?_⟩
  · have := length_le_card h1 h3; omega
  · have := length_le_card h1 h3; omega
  · have hnd : (l₁ ++ l₂).Nodup :=
      List.nodup_append.2 ⟨h1, h2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩
    have := length_le_card hnd (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · exact h4 x hx)
    rw [List.length_append] at this; omega

/-- The values of T(r) at positions 2 + i of either gadget of its chain (the sub-interiors). -/
theorem c2_sub_a {a b : ℕ} {ga gb : ℕ → ℕ} {i : ℕ} (hi : i < a) :
    chain2V a ga b gb (2 + i) = ga i + 2 := by
  rw [c2_low (by omega), gadV_mid (by omega) (by omega), Nat.add_sub_cancel_left]

theorem c2_sub_b {a b : ℕ} {ga gb : ℕ → ℕ} {i : ℕ} (hi : i < b) :
    chain2V a ga b gb (a + 3 + 2 + i) = (a + 3) + (gb i + 2) := by
  rw [c2_mid (by omega) (by omega), show a + 3 + 2 + i - (a + 3) = 2 + i by omega,
    gadV_mid (by omega) (by omega), Nat.add_sub_cancel_left]
end RhoMin

open RhoMin

theorem solution : ∀ (k r : ℕ) (f : ℕ → ℕ) (q : ℕ), r % 2 = 1 → r < 2 ^ (k + 3) → q % 2 = 0 →
    (∀ i < r, f (q + i) = q + T r i) →
    Bnd f (Finset.Ico q (q + r)) q (q + r - 1) (14 * k + 14) (7 * k + 7) (14 * k + 14)
  | 0, r, f, q, _, hlt, _, _ => leaf_bounds (by simp at hlt; omega) (by simp at hlt; omega)
      (by simp at hlt; omega)
  | k + 1, r, f, q, hr, hlt, hq, hS => by
    by_cases h : r < 9
    · exact leaf_bounds (by omega) (by omega) (by omega)
    obtain ⟨sa, sb, ss, la, lb⟩ := sp_facts (m := r - 7) (by omega) (by omega)
    set a := spA (r - 7)
    set b := spB (r - 7)
    obtain ⟨a1, a2, a3, a4, -⟩ := T_interior a sa
    obtain ⟨b1, b2, b3, b4, -⟩ := T_interior b sb
    have hT : T r = chain2V a (T a) b (T b) := T_big h
    have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
    have hF : Fits f (cp2 q a (T a) b (T b) true) :=
      fits_chain2 hq sa sb a1 b1 a2 b2 a3 b3 a4 b4 (fun i hi => by
        rw [hS i (by simp at hi; omega), hT])
    have Ha := solution k a f (q + 2) sa (by omega) (by omega) (fun i hi => by
      rw [show q + 2 + i = q + (2 + i) by omega, hS _ (by omega), hT, c2_sub_a hi]; omega)
    have Hb := solution k b f (q + (a + 3) + 2) sb (by omega) (by omega) (fun i hi => by
      rw [show q + (a + 3) + 2 + i = q + (a + 3 + 2 + i) by omega, hS _ (by omega), hT, c2_sub_b hi]
      omega)
    obtain ⟨hR, hL, hM⟩ := chain2_bounds hF Ha Hb (n' := q + r) (cK := q + r - 1) (by simp; omega)
      (by omega)
    exact ⟨hR.mono (by omega), hL.mono (by omega), hM.mono (by omega)⟩
