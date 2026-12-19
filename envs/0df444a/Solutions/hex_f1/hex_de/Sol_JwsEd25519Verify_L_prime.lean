-- Prove2me | solution 1 for JwsEd25519Verify.L_prime
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:30:30.360483+00:00
-- url     : https://prove2.me/submissions/6e48d389-6114-4bff-b39e-d4fb0f7a685b

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace PrattLib

/-- Square-and-multiply modular power with a fuel bound; kernel-evaluable. -/
def pmAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
      if e = 0 then acc
      else pmAux f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

def powMod (b e m : ℕ) : ℕ := pmAux 300 b e m 1

theorem pmAux_spec (m : ℕ) : ∀ (f b e acc : ℕ), e < 2 ^ f →
    pmAux f b e m acc % m = acc * b ^ e % m
  | 0, b, e, acc, h => by
      have : e = 0 := by simpa using h
      subst this
      simp [pmAux]
  | f + 1, b, e, acc, h => by
      unfold pmAux
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg he]
        have hlt : e / 2 < 2 ^ f := by
          have : e < 2 * 2 ^ f := by rw [pow_succ] at h; omega
          omega
        have ih := pmAux_spec m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) hlt
        refine ih.trans ?_
        have hb : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
          (Nat.mod_modEq _ _).pow _
        have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases h2 : e % 2 = 1
        · rw [if_pos h2]
          have h1 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
          have := h1.mul hb
          refine this.trans ?_
          have : acc * b ^ e = acc * b * (b * b) ^ (e / 2) := by
            conv_lhs => rw [he2, h2]
            rw [pow_add, pow_mul]
            ring
          rw [this]
        · rw [if_neg h2]
          have h2' : e % 2 = 0 := by omega
          have := (Nat.ModEq.refl acc).mul hb
          refine this.trans ?_
          have : acc * b ^ e = acc * (b * b) ^ (e / 2) := by
            conv_lhs => rw [he2, h2']
            rw [add_zero, pow_mul]
            ring
          rw [this]

theorem powMod_spec (b e m : ℕ) (he : e < 2 ^ 300) : powMod b e m % m = b ^ e % m := by
  unfold powMod
  rw [pmAux_spec m 300 b e 1 he]
  simp

theorem cover_aux (r : ℕ) (hr : r.Prime) : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    r ∣ (l.map fun x => x.1 ^ x.2).prod → ∃ x ∈ l, r = x.1
  | [], _, h => by
      simp at h
      exact absurd h hr.one_lt.ne'
  | x :: l, hp, h => by
      simp only [List.map_cons, List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hr (hp x (by simp))).1 (hr.dvd_of_dvd_pow h1)
        exact ⟨x, by simp, this⟩
      · obtain ⟨y, hy, hry⟩ := cover_aux r hr l (fun z hz => hp z (by simp [hz])) h1
        exact ⟨y, by simp [hy], hry⟩

theorem pratt_step (n a : ℕ) (fe : List (ℕ × ℕ)) (hn : 1 < n)
    (hprod : n - 1 = (fe.map fun x => x.1 ^ x.2).prod)
    (hq : ∀ x ∈ fe, x.1.Prime) (hone : powMod a (n - 1) n % n = 1)
    (hne : ∀ x ∈ fe, powMod a ((n - 1) / x.1) n % n ≠ 1) (hbig : n - 1 < 2 ^ 300) :
    n.Prime := by
  have h1 : (a : ZMod n) ^ (n - 1) = 1 := by
    have h := powMod_spec a (n - 1) n hbig
    rw [hone] at h
    have h' : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff', ← h, Nat.mod_eq_of_lt hn]
    simpa using h'
  apply lucas_primality n (a : ZMod n) h1
  intro r hr hdvd h
  have hdvd' : r ∣ (fe.map fun x => x.1 ^ x.2).prod := hprod ▸ hdvd
  obtain ⟨x, hx, hrx⟩ := cover_aux r hr fe hq hdvd'
  have hlt : (n - 1) / r < 2 ^ 300 := lt_of_le_of_lt (Nat.div_le_self _ _) hbig
  have h' : ((a ^ ((n - 1) / r) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn] at h'
  have hspec := powMod_spec a ((n - 1) / r) n hlt
  rw [h'] at hspec
  subst hrx
  exact hne x hx hspec


theorem pr0 : Nat.Prime 2 := by norm_num

theorem pr1 : Nat.Prime 3 := by norm_num

theorem pr2 : Nat.Prime 65147 := by norm_num

theorem pr3 : Nat.Prime 353 := by norm_num

theorem pr4 : Nat.Prime 57467 := by norm_num

theorem pr5 : Nat.Prime 132049 := by norm_num

theorem pr6 : Nat.Prime 1923133 := by norm_num

theorem pr7 : Nat.Prime 31 := by norm_num

theorem pr8 : Nat.Prime 107 := by norm_num

theorem pr9 : Nat.Prime 223 := by norm_num

theorem pr10 : Nat.Prime 4153 := by norm_num

theorem pr11 : Nat.Prime 430751 := by norm_num

theorem pr12 : Nat.Prime 31757755568855353 := by
  refine pratt_step 31757755568855353 10 [(2, 3), (3, 1), (31, 1), (107, 1), (223, 1), (4153, 1), (430751, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr7
  · exact pr8
  · exact pr9
  · exact pr10
  · exact pr11

theorem pr13 : Nat.Prime 5 := by norm_num

theorem pr14 : Nat.Prime 75707 := by norm_num

theorem pr15 : Nat.Prime 13 := by norm_num

theorem pr16 : Nat.Prime 2437 := by norm_num

theorem pr17 : Nat.Prime 569003 := by norm_num

theorem pr18 : Nat.Prime 2773320623 := by
  refine pratt_step 2773320623 5 [(2, 1), (2437, 1), (569003, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr0
  · exact pr16
  · exact pr17

theorem pr19 : Nat.Prime 72106336199 := by
  refine pratt_step 72106336199 7 [(2, 1), (13, 1), (2773320623, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr0
  · exact pr15
  · exact pr18

theorem pr20 : Nat.Prime 7 := by norm_num

theorem pr21 : Nat.Prime 19 := by norm_num

theorem pr22 : Nat.Prime 47 := by norm_num

theorem pr23 : Nat.Prime 127 := by norm_num

theorem pr24 : Nat.Prime 8574133 := by norm_num

theorem pr25 : Nat.Prime 1919519569386763 := by
  refine pratt_step 1919519569386763 2 [(2, 1), (3, 1), (7, 1), (19, 1), (47, 2), (127, 1), (8574133, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr20
  · exact pr21
  · exact pr22
  · exact pr23
  · exact pr24

theorem pr26 : Nat.Prime 75445702479781427272750846543864801 := by
  refine pratt_step 75445702479781427272750846543864801 7 [(2, 5), (3, 2), (5, 2), (75707, 1), (72106336199, 1), (1919519569386763, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr13
  · exact pr14
  · exact pr19
  · exact pr25

theorem pr27 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  refine pratt_step 74058212732561358302231226437062788676166966415465897661863160754340907 2 [(2, 1), (3, 1), (353, 1), (57467, 1), (132049, 1), (1923133, 1), (31757755568855353, 1), (75445702479781427272750846543864801, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr3
  · exact pr4
  · exact pr5
  · exact pr6
  · exact pr12
  · exact pr26

theorem prime_p_aux : Nat.Prime (2 ^ 255 - 19) := by
  refine pratt_step (2 ^ 255 - 19) 2 [(2, 2), (3, 1), (65147, 1), (74058212732561358302231226437062788676166966415465897661863160754340907, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr0
  · exact pr1
  · exact pr2
  · exact pr27

end PrattLib

namespace PrattLib

theorem prL0 : Nat.Prime (2) := by norm_num

theorem prL1 : Nat.Prime (3) := by norm_num

theorem prL2 : Nat.Prime (11) := by norm_num

theorem prL3 : Nat.Prime (23) := by norm_num

theorem prL4 : Nat.Prime (14741173) := by norm_num

theorem prL5 : Nat.Prime (58964693) := by
  refine pratt_step (58964693) 2 [(2, 2), (14741173, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact prL0
  · exact prL4

theorem prL6 : Nat.Prime (30703) := by norm_num

theorem prL7 : Nat.Prime (82163) := by norm_num

theorem prL8 : Nat.Prime (22111) := by norm_num

theorem prL9 : Nat.Prime (132667) := by
  refine pratt_step (132667) 5 [(2, 1), (3, 1), (22111, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL8

theorem prL10 : Nat.Prime (17231) := by norm_num

theorem prL11 : Nat.Prime (137849) := by
  refine pratt_step (137849) 3 [(2, 3), (17231, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact prL0
  · exact prL10

theorem prL12 : Nat.Prime (3044861653679985063343) := by
  refine pratt_step (3044861653679985063343) 5 [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL2
  · exact prL6
  · exact prL7
  · exact prL9
  · exact prL11

theorem prL13 : Nat.Prime (198211423230930754013084525763697) := by
  refine pratt_step (198211423230930754013084525763697) 5 [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL3
  · exact prL5
  · exact prL12

theorem prL14 : Nat.Prime (7) := by norm_num

theorem prL15 : Nat.Prime (269) := by norm_num

theorem prL16 : Nat.Prime (5) := by norm_num

theorem prL17 : Nat.Prime (73) := by norm_num

theorem prL18 : Nat.Prime (307) := by norm_num

theorem prL19 : Nat.Prime (5879) := by norm_num

theorem prL20 : Nat.Prime (292386187) := by
  refine pratt_step (292386187) 2 [(2, 1), (3, 4), (307, 1), (5879, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL18
  · exact prL19

theorem prL21 : Nat.Prime (213441916511) := by
  refine pratt_step (213441916511) 13 [(2, 1), (5, 1), (73, 1), (292386187, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL17
  · exact prL20

theorem prL22 : Nat.Prime (1361) := by norm_num

theorem prL23 : Nat.Prime (2851) := by norm_num

theorem prL24 : Nat.Prime (41) := by norm_num

theorem prL25 : Nat.Prime (43) := by norm_num

theorem prL26 : Nat.Prime (3797) := by norm_num

theorem prL27 : Nat.Prime (531581) := by
  refine pratt_step (531581) 2 [(2, 2), (5, 1), (7, 1), (3797, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL14
  · exact prL26

theorem prL28 : Nat.Prime (2551) := by norm_num

theorem prL29 : Nat.Prime (1224481) := by
  refine pratt_step (1224481) 13 [(2, 5), (3, 1), (5, 1), (2551, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL16
  · exact prL28

theorem prL30 : Nat.Prime (1257559732178653) := by
  refine pratt_step (1257559732178653) 2 [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL14
  · exact prL3
  · exact prL27
  · exact prL29

theorem prL31 : Nat.Prime (4434155615661930479) := by
  refine pratt_step (4434155615661930479) 17 [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL24
  · exact prL25
  · exact prL30

theorem prL32 : Nat.Prime (172054593956031949258510691) := by
  refine pratt_step (172054593956031949258510691) 2 [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL16
  · exact prL22
  · exact prL23
  · exact prL31

theorem prL33 : Nat.Prime (19757330305831588566944191468367130476339) := by
  refine pratt_step (19757330305831588566944191468367130476339) 2 [(2, 1), (269, 1), (213441916511, 1), (172054593956031949258510691, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL15
  · exact prL21
  · exact prL32

theorem prL34 : Nat.Prime (276602624281642239937218680557139826668747) := by
  refine pratt_step (276602624281642239937218680557139826668747) 2 [(2, 1), (7, 1), (19757330305831588566944191468367130476339, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact prL0
  · exact prL14
  · exact prL33

theorem prime_L_aux : Nat.Prime (2 ^ 252 + 27742317777372353535851937790883648493) := by
  refine pratt_step (2 ^ 252 + 27742317777372353535851937790883648493) 2 [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1), (276602624281642239937218680557139826668747, 1)] (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact prL0
  · exact prL1
  · exact prL2
  · exact prL13
  · exact prL34

end PrattLib

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_main_L_prime : Nat.Prime L := by
  have := PrattLib.prime_L_aux
  unfold L; exact this

end JwsEd25519Verify

open JwsEd25519Verify JwsEd25519Curve JwsEd25519Enc

theorem solution :
    Nat.Prime L :=
  JwsEd25519Verify.aux_main_L_prime
