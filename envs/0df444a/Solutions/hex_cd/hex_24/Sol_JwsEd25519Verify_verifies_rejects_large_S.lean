-- Prove2me | solution 1 for JwsEd25519Verify.verifies_rejects_large_S
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:42:58.171619+00:00
-- url     : https://prove2.me/submissions/a146d284-9e53-4fa4-ab1c-16a2c292fcf4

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

set_option exponentiation.threshold 2000

namespace JwsEd25519Enc

theorem aux_length_leBytes : ∀ (k n : ℕ), (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [leBytes, aux_length_leBytes k]

theorem aux_leValue_leBytes : ∀ (k n : ℕ), leValue (leBytes k n) = n % 256 ^ k
  | 0, n => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | k + 1, n => by
      simp only [leBytes, leValue, aux_leValue_leBytes k]
      have hv : (byteOf (n % 256)).val = n % 256 := by simp [byteOf, Fin.ofNat]
      rw [hv, pow_succ', Nat.mod_mul]

theorem aux_take_leBytes : ∀ (k n : ℕ), (leBytes (k + 1) n).take k = leBytes k n
  | 0, _ => rfl
  | k + 1, n => by
      have h : leBytes (k + 2) n = byteOf (n % 256) :: leBytes (k + 1) (n / 256) := rfl
      rw [h, List.take_succ_cons, aux_take_leBytes k (n / 256)]
      rfl

theorem aux_getLast_leBytes : ∀ (k n : ℕ),
    (leBytes (k + 1) n).getLast? = some (byteOf (n / 256 ^ k % 256))
  | 0, n => by simp [leBytes]
  | k + 1, n => by
      have h : leBytes (k + 2) n = byteOf (n % 256) :: leBytes (k + 1) (n / 256) := rfl
      rw [h, List.getLast?_cons, aux_getLast_leBytes k (n / 256)]
      simp only [Option.getD_some]
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

theorem aux_p_lt : p < 2 ^ 255 := by unfold p; norm_num
theorem aux_p_odd : p % 2 = 1 := by unfold p; norm_num
theorem aux_L_lt : L < 2 ^ 253 := by unfold L; norm_num

theorem aux_byteOf_val (n : ℕ) : (byteOf n).val = n % 256 := by simp [byteOf, Fin.ofNat]

theorem aux_encodePoint_val {x y : ℕ} (hy : y < p) :
    y + 2 ^ 255 * (x % 2) < 2 ^ 256 := by
  have := aux_p_lt
  have h2 : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : 2 ^ 255 * (x % 2) ≤ 2 ^ 255 * 1 := Nat.mul_le_mul_left _ (by omega)
  have : (2:ℕ) ^ 256 = 2 ^ 255 + 2 ^ 255 := by norm_num
  omega

theorem aux_leBytes32 (n : ℕ) (h : n < 2 ^ 256) : leValue (leBytes 32 n) = n := by
  rw [aux_leValue_leBytes]
  exact Nat.mod_eq_of_lt (by norm_num; exact h)

theorem aux_mod255 {x y : ℕ} (hy : y < p) :
    (y + 2 ^ 255 * (x % 2)) % 2 ^ 255 = y ∧ (y + 2 ^ 255 * (x % 2)) / 2 ^ 255 = x % 2 := by
  have h255 := aux_p_lt
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]; simp

theorem aux_main_encodePoint_length (x y : ℕ) : (encodePoint x y).length = 32 := by
  simp [encodePoint, aux_length_leBytes]

theorem aux_main_splitPoint_encodePoint (x y : ℕ) (hy : y < p) :
    splitPoint (encodePoint x y) = some (y, x % 2) := by
  have hv := aux_leBytes32 _ (aux_encodePoint_val (x := x) hy)
  have hm := aux_mod255 (x := x) hy
  unfold splitPoint encodePoint
  rw [if_pos (by simp [aux_length_leBytes]), hv, hm.1, hm.2, if_pos hy]

theorem aux_leValue_lt : ∀ (s : List Byte), leValue s < 256 ^ s.length
  | [] => by simp [leValue]
  | b :: bs => by
      have ih := aux_leValue_lt bs
      have hb := b.isLt
      simp only [leValue, List.length_cons, pow_succ]
      nlinarith

theorem aux_leBytes_leValue : ∀ (s : List Byte), leBytes s.length (leValue s) = s
  | [] => rfl
  | b :: bs => by
      have h1 : (b.val + 256 * leValue bs) % 256 = b.val := by
        have := b.isLt; omega
      have h2 : (b.val + 256 * leValue bs) / 256 = leValue bs := by
        have := b.isLt; omega
      simp only [leValue, List.length_cons, leBytes, h1, h2, aux_leBytes_leValue bs]
      congr 1
      apply Fin.ext
      simp [byteOf, Fin.ofNat, Nat.mod_eq_of_lt b.isLt]

end JwsEd25519Enc

namespace JwsEd25519Enc

theorem aux_main_decodeScalar_encodeScalar (S : ℕ) (h : S < L) :
    decodeScalar (encodeScalar S) = some S := by
  have h253 := aux_L_lt
  have hlt : S < 2 ^ 256 := lt_trans h (lt_trans h253 (by norm_num))
  unfold decodeScalar encodeScalar
  rw [aux_leBytes32 S hlt, if_pos ⟨by simp [aux_length_leBytes], h⟩]

theorem aux_main_decodeScalar_noncanonical (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    decodeScalar (encodeScalar S) = none := by
  unfold decodeScalar encodeScalar
  rw [aux_leBytes32 S h2, if_neg (by omega)]

end JwsEd25519Enc

namespace EdAlg

variable {K : Type} [Field K]

/-- If d x1 x2 y1 y2 = ε with ε² = 1 on the curve -x² + y² = 1 + d x² y², i² = -1 and 2 ≠ 0,
then d is a square. -/
theorem e_eq_sign_square (d i : K) (hi : i * i = -1) (h2ne : (2 : K) ≠ 0) (ε : K) (hε : ε * ε = 1)
    (x1 y1 x2 y2 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (he : d * x1 * x2 * y1 * y2 = ε) : IsSquare d := by
  have hε0 : ε ≠ 0 := by
    intro h; rw [h] at hε; simp at hε
  have hi0 : i ≠ 0 := by
    intro h; rw [h] at hi; simp at hi
  have hm1 : x1 * y1 ≠ 0 := by
    intro h
    apply hε0
    rw [← he]
    have : d * x1 * x2 * y1 * y2 = d * (x1 * y1) * x2 * y2 := by ring
    rw [this, h]; simp
  have key : ∀ (s : K), s * s = 1 →
      d * (x1 * y1) ^ 2 * (i * x2 + s * y2) ^ 2 = (i * x1 + s * ε * y1) ^ 2 := by
    intro s hs
    have hs' : s ^ 2 = 1 := by simpa [sq] using hs
    have hi' : i ^ 2 = -1 := by simpa [sq] using hi
    have hε' : ε ^ 2 = 1 := by simpa [sq] using hε
    grind
  have fin : ∀ (s : K), s * s = 1 → i * x2 + s * y2 ≠ 0 → IsSquare d := by
    intro s hs hA
    refine ⟨(i * x1 + s * ε * y1) / ((x1 * y1) * (i * x2 + s * y2)), ?_⟩
    have k := key s hs
    have hden : (x1 * y1) * (i * x2 + s * y2) ≠ 0 := mul_ne_zero hm1 hA
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden hden)]
    linear_combination k
  by_cases hA : i * x2 + y2 = 0
  · apply fin (-1) (by simp)
    intro hB
    have hB' : i * x2 + (-1) * y2 = i * x2 - y2 := by ring
    rw [hB'] at hB
    have h2x : (2 : K) * (i * x2) = 0 := by linear_combination hA + hB
    have hix : i * x2 = 0 := by
      rcases mul_eq_zero.1 h2x with h | h
      · exact absurd h h2ne
      · exact h
    have hx2 : x2 = 0 := by
      rcases mul_eq_zero.1 hix with h | h
      · exact absurd h hi0
      · exact h
    have hy2 : y2 = 0 := by
      rw [hix] at hA; simpa using hA
    rw [hx2, hy2] at h2
    simp at h2
  · exact fin 1 (by simp) (by simpa using hA)


/-- the curve -x² + y² = 1 + d x² y² -/
def OnC (d : K) (P : K × K) : Prop := -P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2

/-- affine addition -/
def addK (d : K) (P Q : K × K) : K × K :=
  ((P.1 * Q.2 + Q.1 * P.2) * (1 + d * P.1 * Q.1 * P.2 * Q.2)⁻¹,
   (P.2 * Q.2 + P.1 * Q.1) * (1 - d * P.1 * Q.1 * P.2 * Q.2)⁻¹)

theorem complete (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q : K × K) (hP : OnC d P) (hQ : OnC d Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  constructor
  · intro h
    apply hd
    refine e_eq_sign_square d i hi h2 (-1) (by simp) P.1 P.2 Q.1 Q.2 hP hQ ?_
    linear_combination h
  · intro h
    apply hd
    refine e_eq_sign_square d i hi h2 1 (by simp) P.1 P.2 Q.1 Q.2 hP hQ ?_
    linear_combination -h

theorem add_onC (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q : K × K) (hP : OnC d P) (hQ : OnC d Q) : OnC d (addK d P Q) := by
  obtain ⟨hp, hm⟩ := complete d i hd hi h2 P Q hP hQ
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  simp only [OnC, addK] at hP hQ hp hm ⊢
  generalize hA : 1 + d * x1 * x2 * y1 * y2 = A at *
  generalize hB : 1 - d * x1 * x2 * y1 * y2 = B at *
  field_simp
  grind

theorem key_x (d x1 y1 x2 y2 x3 y3 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : -x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((x1 * y2 + x2 * y1) * (1 - d * x1 * x2 * y1 * y2) * y3
        + x3 * (y1 * y2 + x1 * x2) * (1 + d * x1 * x2 * y1 * y2)) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3)
        + d * x1 * y1 * (x2 * y3 + x3 * y2) * (y2 * y3 + x2 * x3))
    = (x1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3)
        + (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3) * y1) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)
        + d * (x1 * y2 + x2 * y1) * (y1 * y2 + x1 * x2) * x3 * y3) := by
  grind

theorem key_y (d x1 y1 x2 y2 x3 y3 : K)
    (h1 : -x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : -x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((y1 * y2 + x1 * x2) * (1 + d * x1 * x2 * y1 * y2) * y3
        + (x1 * y2 + x2 * y1) * (1 - d * x1 * x2 * y1 * y2) * x3) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3)
        - d * x1 * y1 * (x2 * y3 + x3 * y2) * (y2 * y3 + x2 * x3))
    = (y1 * (y2 * y3 + x2 * x3) * (1 + d * x2 * x3 * y2 * y3)
        + x1 * (x2 * y3 + x3 * y2) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)
        - d * (x1 * y2 + x2 * y1) * (y1 * y2 + x1 * x2) * x3 * y3) := by
  grind


theorem addK_comm (d : K) (P Q : K × K) : addK d P Q = addK d Q P := by
  unfold addK
  ext <;> simp only <;> ring

theorem addK_zero (d : K) (P : K × K) : addK d P (0, 1) = P := by
  unfold addK
  ext <;> simp

theorem addK_neg (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P : K × K) (hP : OnC d P) : addK d P (-P.1, P.2) = (0, 1) := by
  have hQ : OnC d (-P.1, P.2) := by
    simp only [OnC] at hP ⊢; simpa using hP
  obtain ⟨hp, hm⟩ := complete d i hd hi h2 P (-P.1, P.2) hP hQ
  unfold addK
  simp only [OnC] at hP
  ext
  · simp only; ring_nf
  · simp only at hm ⊢
    have e : (P.2 * P.2 + P.1 * -P.1) = (1 - d * P.1 * -P.1 * P.2 * P.2) := by
      linear_combination hP
    rw [e]
    exact mul_inv_cancel₀ hm

theorem addK_assoc (d i : K) (hd : ¬ IsSquare d) (hi : i * i = -1) (h2 : (2 : K) ≠ 0)
    (P Q R : K × K) (hP : OnC d P) (hQ : OnC d Q) (hR : OnC d R) :
    addK d (addK d P Q) R = addK d P (addK d Q R) := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  obtain ⟨x3, y3⟩ := R
  have hS := add_onC d i hd hi h2 _ _ hP hQ
  have hT := add_onC d i hd hi h2 _ _ hQ hR
  obtain ⟨a12, b12⟩ := complete d i hd hi h2 _ _ hP hQ
  obtain ⟨a23, b23⟩ := complete d i hd hi h2 _ _ hQ hR
  obtain ⟨cL, dL⟩ := complete d i hd hi h2 _ _ hS hR
  obtain ⟨cR, dR⟩ := complete d i hd hi h2 _ _ hP hT
  have kx := key_x d x1 y1 x2 y2 x3 y3 hP hQ hR
  have ky := key_y d x1 y1 x2 y2 x3 y3 hP hQ hR
  simp only [addK] at a12 b12 a23 b23 cL dL cR dR ⊢
  simp only [OnC] at hP hQ hR
  generalize hA : 1 + d * x1 * x2 * y1 * y2 = A at *
  generalize hB : 1 - d * x1 * x2 * y1 * y2 = B at *
  generalize hA' : 1 + d * x2 * x3 * y2 * y3 = A' at *
  generalize hB' : 1 - d * x2 * x3 * y2 * y3 = B' at *
  generalize hC : 1 + d * ((x1 * y2 + x2 * y1) * A⁻¹) * x3 * ((y1 * y2 + x1 * x2) * B⁻¹) * y3 = C at *
  generalize hD : 1 - d * ((x1 * y2 + x2 * y1) * A⁻¹) * x3 * ((y1 * y2 + x1 * x2) * B⁻¹) * y3 = D at *
  generalize hC' : 1 + d * x1 * ((x2 * y3 + x3 * y2) * A'⁻¹) * y1 * ((y2 * y3 + x2 * x3) * B'⁻¹) = C' at *
  generalize hD' : 1 - d * x1 * ((x2 * y3 + x3 * y2) * A'⁻¹) * y1 * ((y2 * y3 + x2 * x3) * B'⁻¹) = D' at *
  field_simp at hC hD hC' hD'
  ext
  · simp only
    field_simp
    linear_combination (-((x1 * y2 + x2 * y1) * y3 * B + A * x3 * (y2 * y1 + x1 * x2))) * hC'
      + kx + (x1 * (y2 * y3 + x2 * x3) * A' + y1 * B' * (x2 * y3 + y2 * x3)) * hC
  · simp only
    field_simp
    linear_combination (-((y1 * y2 + x1 * x2) * A * y3 + (x1 * y2 + x2 * y1) * B * x3)) * hD'
      + ky + (y1 * (y2 * y3 + x2 * x3) * A' + x1 * (x2 * y3 + y2 * x3) * B') * hD

end EdAlg

namespace JwsEd25519Curve

open JwsEd25519Enc

theorem aux_p_eq : p = 2 ^ 255 - 19 := rfl

theorem aux_p_prime : Nat.Prime p := by
  rw [aux_p_eq]; exact PrattLib.prime_p_aux

instance aux_fact : Fact (Nat.Prime p) := ⟨aux_p_prime⟩

theorem aux_two_ne : (2 : Fp) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : Fp) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have hp : 2 ^ 254 < p := by unfold p; norm_num
  have : (2:ℕ) < 2 ^ 254 := by norm_num
  omega

theorem aux_sqrtm1 : ∃ i : Fp, i * i = -1 := by
  have : IsSquare (-1 : Fp) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    unfold p; norm_num
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr.symm⟩

theorem aux_c_ne : (121666 : Fp) ≠ 0 := by
  intro h
  have h' : ((121666 : ℕ) : Fp) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have hp : 2 ^ 254 < p := by unfold p; norm_num
  have : (121666:ℕ) < 2 ^ 254 := by norm_num
  omega

/-- The natural number `(p - 121665) * 121666`, congruent to `-121665 * 121666`. -/
def aux_M : ℕ := (p - 121665) * 121666

theorem aux_M_cast : ((aux_M : ℕ) : Fp) = -121665 * 121666 := by
  unfold aux_M
  have hle : 121665 ≤ p := by unfold p; norm_num
  push_cast [Nat.cast_sub hle]
  rw [ZMod.natCast_self]
  ring

theorem aux_M_pow : ((aux_M : ℕ) : Fp) ^ (p / 2) = -1 := by
  have hbig : p / 2 < 2 ^ 300 := by unfold p; decide +kernel
  have hcalc : PrattLib.powMod aux_M (p / 2) p % p = p - 1 := by
    unfold aux_M p; decide +kernel
  have hs := PrattLib.powMod_spec aux_M (p / 2) p hbig
  rw [hcalc] at hs
  have h' : (((aux_M ^ (p / 2) : ℕ)) : Fp) = ((p - 1 : ℕ) : Fp) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [← hs]
    have : 1 < p := aux_p_prime.one_lt
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  push_cast at h'
  rw [h']
  have hp1 : 1 ≤ p := aux_p_prime.one_lt.le
  rw [Nat.cast_sub hp1, ZMod.natCast_self]; simp

theorem aux_d_nonsquare : ¬ IsSquare d := by
  rintro ⟨r, hr⟩
  have hc := aux_c_ne
  have hM : ((aux_M : ℕ) : Fp) = (r * 121666) * (r * 121666) := by
    rw [aux_M_cast]
    have : d * 121666 ^ 2 = -121665 * 121666 := by
      unfold d; field_simp
    rw [← this, hr]; ring
  have hne : ((aux_M : ℕ) : Fp) ≠ 0 := by
    intro h0
    have := aux_M_pow
    rw [h0, zero_pow (by unfold p; norm_num)] at this
    simp at this
  have hsq : IsSquare ((aux_M : ℕ) : Fp) := ⟨r * 121666, hM⟩
  have := (ZMod.euler_criterion p hne).1 hsq
  rw [aux_M_pow] at this
  have h2 := aux_two_ne
  have : (2 : Fp) = 0 := by linear_combination -this
  exact h2 this

theorem aux_main_p_prime : Nat.Prime p := aux_p_prime

theorem aux_main_d_nonsquare : ¬ IsSquare d := aux_d_nonsquare

theorem aux_main_neg_one_square : ∃ i : Fp, i * i = -1 := aux_sqrtm1

end JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

theorem aux_main_add_complete (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.complete d i aux_d_nonsquare hi aux_two_ne P Q hP hQ

theorem aux_main_add_onCurve (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.add_onC d i aux_d_nonsquare hi aux_two_ne P Q hP hQ

theorem aux_main_zero_onCurve : OnCurve zero := by
  unfold OnCurve zero; simp

theorem aux_main_neg_onCurve (P : Fp × Fp) (hP : OnCurve P) : OnCurve (neg P) := by
  unfold OnCurve neg at *; simpa using hP

theorem aux_main_add_comm (P Q : Fp × Fp) : add P Q = add Q P :=
  EdAlg.addK_comm d P Q

theorem aux_main_add_zero (P : Fp × Fp) : add P zero = P :=
  EdAlg.addK_zero d P

theorem aux_main_add_neg (P : Fp × Fp) (hP : OnCurve P) : add P (neg P) = zero := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.addK_neg d i aux_d_nonsquare hi aux_two_ne P hP

theorem aux_main_add_assoc (P Q R : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q)
    (hR : OnCurve R) : add (add P Q) R = add P (add Q R) := by
  obtain ⟨i, hi⟩ := aux_sqrtm1
  exact EdAlg.addK_assoc d i aux_d_nonsquare hi aux_two_ne P Q R hP hQ hR

theorem aux_main_B_onCurve : OnCurve B := by
  have hc := aux_c_ne
  have hd : d * 121666 = -121665 := by unfold d; field_simp
  have key : 121666 * (-(15112221349535400772501151409588531511454012693041857206046113283949847762202 : Fp) ^ 2
      + (46316835694926478169428394003475163141307993866256225615783033603165251855960 : Fp) ^ 2)
      = 121666 + (-121665) * (15112221349535400772501151409588531511454012693041857206046113283949847762202 : Fp) ^ 2
        * (46316835694926478169428394003475163141307993866256225615783033603165251855960 : Fp) ^ 2 := by
    decide +kernel
  unfold OnCurve B
  simp only
  apply mul_left_cancel₀ hc
  rw [key, ← hd]; ring

end JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

instance aux_nz : NeZero p := ⟨aux_p_prime.ne_zero⟩

theorem aux_pow_neg_one (n : ℕ) (h : PrattLib.powMod n (p / 2) p % p = p - 1) :
    ((n : ℕ) : Fp) ^ (p / 2) = -1 := by
  have hbig : p / 2 < 2 ^ 300 := by unfold p; decide +kernel
  have hs := PrattLib.powMod_spec n (p / 2) p hbig
  rw [h] at hs
  have h' : (((n ^ (p / 2) : ℕ)) : Fp) = ((p - 1 : ℕ) : Fp) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [← hs]
    have : 1 < p := aux_p_prime.one_lt
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  push_cast at h'
  rw [h']
  have hp1 : 1 ≤ p := aux_p_prime.one_lt.le
  rw [Nat.cast_sub hp1, ZMod.natCast_self]; simp

theorem aux_I_sq : ((2 : Fp) ^ ((p - 1) / 4)) * (2 : Fp) ^ ((p - 1) / 4) = -1 := by
  have h := aux_pow_neg_one 2 (by unfold p; decide +kernel)
  have e : (p - 1) / 4 + (p - 1) / 4 = p / 2 := by unfold p; norm_num
  rw [← pow_add, e]
  simpa using h

theorem aux_v_ne (y : Fp) : d * y ^ 2 + 1 ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := aux_sqrtm1
  have hy : y ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  apply aux_d_nonsquare
  refine ⟨i * y⁻¹, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hy)
  have e : (i * y⁻¹ * (i * y⁻¹)) * y ^ 2 = i * i := by field_simp
  rw [e]
  linear_combination h - hi

/-- The candidate root of RFC 8032 section 5.1.3 step 2 is a root up to sign when u/v is a square. -/
theorem aux_cand (u v x : Fp) (hx : v * x ^ 2 = u) :
    v * (u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)) ^ 2 = u ∨
    v * (u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)) ^ 2 = -u := by
  by_cases hu : u = 0
  · left
    subst hu; simp
  have hv : v ≠ 0 := by
    intro h0; apply hu; rw [← hx, h0]; simp
  have hw : u * v ^ 7 ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hv)
  have hsq : IsSquare (u * v ^ 7) := ⟨v ^ 4 * x, by rw [← hx]; ring⟩
  have heul := (ZMod.euler_criterion p hw).1 hsq
  set t := (u * v ^ 7) ^ ((p - 1) / 4) with ht
  have htt : t * t = 1 := by
    rw [ht, ← pow_add]
    have e : (p - 1) / 4 + (p - 1) / 4 = p / 2 := by unfold p; norm_num
    rw [e]; exact heul
  have hk : (u * v ^ 7) ^ ((p - 5) / 8) * (u * v ^ 7) ^ ((p - 5) / 8) * (u * v ^ 7) = t := by
    have e : (p - 5) / 8 + (p - 5) / 8 + 1 = (p - 1) / 4 := by unfold p; norm_num
    rw [ht, ← pow_add, ← pow_succ, e]
  have key : v * (u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)) ^ 2 = u * t := by
    rw [← hk]; ring
  rcases mul_self_eq_one_iff.1 htt with h | h
  · left; rw [key, h]; ring
  · right; rw [key, h]; ring

/-- The decoding of section 5.1.3 steps 3 and 4 once a candidate root `r` is chosen. -/
def aux_fin (y : Fp) (b : ℕ) (r : Fp) : Option (Fp × Fp) :=
  if r = 0 ∧ b = 1 then none
  else if r.val % 2 = b then some (r, y) else some (-r, y)

def aux_decodeY (y : Fp) (b : ℕ) : Option (Fp × Fp) :=
  let u : Fp := y ^ 2 - 1
  let v : Fp := d * y ^ 2 + 1
  let x : Fp := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
  if v * x ^ 2 = u then aux_fin y b x
  else if v * x ^ 2 = -u then aux_fin y b (x * 2 ^ ((p - 1) / 4))
  else none

theorem aux_decodePoint_eq (s : List Byte) :
    decodePoint s = (splitPoint s).bind fun r => aux_decodeY (r.1 : Fp) r.2 := by
  unfold decodePoint aux_decodeY aux_fin
  rfl

theorem aux_fin_some (y : Fp) (b : ℕ) (hb : b ≤ 1) (r : Fp) (Q : Fp × Fp)
    (h : aux_fin y b r = some Q) : Q.2 = y ∧ (Q.1 = r ∨ Q.1 = -r) ∧ Q.1.val % 2 = b := by
  have hodd := aux_p_odd
  unfold aux_fin at h
  by_cases h0 : r = 0 ∧ b = 1
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : r.val % 2 = b
  · rw [if_pos h1] at h
    cases h
    exact ⟨rfl, Or.inl rfl, h1⟩
  · rw [if_neg h1] at h
    cases h
    refine ⟨rfl, Or.inr rfl, ?_⟩
    have hr0 : r ≠ 0 := by
      intro hr; apply h1; rw [hr]
      have : b = 0 := by
        by_contra hb0; exact h0 ⟨hr, by omega⟩
      simp [this]
    show (-r).val % 2 = b
    rw [ZMod.neg_val, if_neg hr0]
    have hlt := ZMod.val_lt r
    omega

theorem aux_fin_self (y x r : Fp) (hr : r = x ∨ r = -x) :
    aux_fin y (x.val % 2) r = some (x, y) := by
  have hodd := aux_p_odd
  unfold aux_fin
  by_cases hx : x = 0
  · have hr0 : r = 0 := by rcases hr with h | h <;> simp [h, hx]
    subst hx
    have : (0 : Fp).val = 0 := ZMod.val_zero
    simp [hr0, this]
  · have hxv : x.val ≠ 0 := by
      intro h; apply hx; exact (ZMod.val_eq_zero x).1 h
    have hlt := ZMod.val_lt x
    rcases hr with h | h
    · subst h
      have : ¬ (r = 0 ∧ r.val % 2 = 1) := fun ⟨h0, _⟩ => hx h0
      rw [if_neg this, if_pos rfl]
    · subst h
      have hr0 : -x ≠ 0 := neg_ne_zero.2 hx
      have : ¬ (-x = 0 ∧ x.val % 2 = 1) := fun ⟨h0, _⟩ => hr0 h0
      rw [if_neg this]
      have hneg : (-x).val = p - x.val := by rw [ZMod.neg_val, if_neg hx]
      have hne : (-x).val % 2 ≠ x.val % 2 := by rw [hneg]; omega
      rw [if_neg hne]
      simp

theorem aux_sq_root (y u x r : Fp) (hx : (d * y ^ 2 + 1) * x ^ 2 = u)
    (hr : (d * y ^ 2 + 1) * r ^ 2 = u) : r = x ∨ r = -x := by
  have hv := aux_v_ne y
  have : r ^ 2 = x ^ 2 := mul_left_cancel₀ hv (hr.trans hx.symm)
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

end JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

theorem aux_decodeY_curve (x y : Fp) (hP : OnCurve (x, y)) :
    aux_decodeY y (x.val % 2) = some (x, y) := by
  have hP' : -x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 := hP
  have hx : (d * y ^ 2 + 1) * x ^ 2 = y ^ 2 - 1 := by linear_combination (-1 : Fp) * hP'
  unfold aux_decodeY
  simp only
  rcases aux_cand (y ^ 2 - 1) (d * y ^ 2 + 1) x hx with h | h
  · rw [if_pos h]
    exact aux_fin_self y x _ (aux_sq_root y _ x _ hx h)
  · by_cases h' : (d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
        ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8)) ^ 2 = y ^ 2 - 1
    · rw [if_pos h']
      exact aux_fin_self y x _ (aux_sq_root y _ x _ hx h')
    · rw [if_neg h', if_pos h]
      refine aux_fin_self y x _ (aux_sq_root y (y ^ 2 - 1) x _ hx ?_)
      have hI := aux_I_sq
      calc (d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
            ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8) * 2 ^ ((p - 1) / 4)) ^ 2
          = ((d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
            ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8)) ^ 2) *
            (2 ^ ((p - 1) / 4) * 2 ^ ((p - 1) / 4)) := by ring
        _ = y ^ 2 - 1 := by rw [h, hI]; ring

theorem aux_decodeY_some (y : Fp) (b : ℕ) (hb : b ≤ 1) (Q : Fp × Fp)
    (h : aux_decodeY y b = some Q) : OnCurve Q ∧ Q.2 = y ∧ Q.1.val % 2 = b := by
  have hI := aux_I_sq
  unfold aux_decodeY at h
  simp only at h
  have curve : ∀ (r : Fp), (d * y ^ 2 + 1) * r ^ 2 = y ^ 2 - 1 →
      aux_fin y b r = some Q → OnCurve Q ∧ Q.2 = y ∧ Q.1.val % 2 = b := by
    intro r hr hf
    obtain ⟨h2, h1, h3⟩ := aux_fin_some y b hb r Q hf
    refine ⟨?_, h2, h3⟩
    have hq : Q.1 ^ 2 = r ^ 2 := by rcases h1 with e | e <;> rw [e] <;> ring
    show -Q.1 ^ 2 + Q.2 ^ 2 = 1 + d * Q.1 ^ 2 * Q.2 ^ 2
    rw [h2, hq]
    linear_combination (-1 : Fp) * hr
  by_cases h1 : (d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
        ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8)) ^ 2 = y ^ 2 - 1
  · rw [if_pos h1] at h
    exact curve _ h1 h
  · rw [if_neg h1] at h
    by_cases h2 : (d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
        ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8)) ^ 2 = -(y ^ 2 - 1)
    · rw [if_pos h2] at h
      refine curve _ ?_ h
      calc (d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
            ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8) * 2 ^ ((p - 1) / 4)) ^ 2
          = ((d * y ^ 2 + 1) * ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 3 *
            ((y ^ 2 - 1) * (d * y ^ 2 + 1) ^ 7) ^ ((p - 5) / 8)) ^ 2) *
            (2 ^ ((p - 1) / 4) * 2 ^ ((p - 1) / 4)) := by ring
        _ = y ^ 2 - 1 := by rw [h2, hI]; ring
    · rw [if_neg h2] at h; cases h

theorem aux_main_decode_encode (P : Fp × Fp) (hP : OnCurve P) :
    decodePoint (encode P) = some P := by
  obtain ⟨x, y⟩ := P
  have hy : y.val < p := ZMod.val_lt y
  have hs := aux_main_splitPoint_encodePoint x.val y.val hy
  rw [aux_decodePoint_eq]
  unfold encode
  simp only
  rw [hs, Option.bind_some]
  simp only
  rw [ZMod.natCast_zmod_val]
  exact aux_decodeY_curve x y hP

theorem aux_main_encode_decode (s : List Byte) (P : Fp × Fp) (h : decodePoint s = some P) :
    OnCurve P ∧ encode P = s := by
  rw [aux_decodePoint_eq] at h
  unfold splitPoint at h
  by_cases hl : s.length = 32
  · rw [if_pos hl] at h
    by_cases hy : leValue s % 2 ^ 255 < p
    · rw [if_pos hy] at h
      rw [Option.bind_some] at h
      have h' := h
      have hlt : leValue s < 2 ^ 256 := by
        have h1 := aux_leValue_lt s
        rw [hl] at h1
        have e : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
        rw [e] at h1; exact h1
      have hb : leValue s / 2 ^ 255 ≤ 1 := by
        have : leValue s < 2 ^ 255 * 2 := by
          have e : (2 : ℕ) ^ 255 * 2 = 2 ^ 256 := by norm_num
          rw [e]; exact hlt
        have := Nat.div_lt_of_lt_mul this
        omega
      obtain ⟨hc, h2, h3⟩ := aux_decodeY_some _ _ hb P h'
      refine ⟨hc, ?_⟩
      unfold encode encodePoint
      have hv : P.2.val = leValue s % 2 ^ 255 := by
        rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hy]
      rw [hv, h3]
      have e := Nat.mod_add_div (leValue s) (2 ^ 255)
      rw [e, ← hl]
      exact aux_leBytes_leValue s
    · rw [if_neg hy] at h; cases h
  · rw [if_neg hl] at h; cases h

end JwsEd25519Curve

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_main_L_prime : Nat.Prime L := by
  have := PrattLib.prime_L_aux
  unfold L; exact this

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

abbrev aux_G : Type := {P : Fp × Fp // OnCurve P}

instance aux_commGroup : CommGroup aux_G where
  mul P Q := ⟨add P.1 Q.1, aux_main_add_onCurve _ _ P.2 Q.2⟩
  one := ⟨zero, aux_main_zero_onCurve⟩
  inv P := ⟨neg P.1, aux_main_neg_onCurve _ P.2⟩
  mul_assoc P Q R := Subtype.ext (aux_main_add_assoc _ _ _ P.2 Q.2 R.2)
  one_mul P := Subtype.ext (by
    show add zero P.1 = P.1
    rw [aux_main_add_comm]; exact aux_main_add_zero _)
  mul_one P := Subtype.ext (aux_main_add_zero _)
  inv_mul_cancel P := Subtype.ext (by
    show add (neg P.1) P.1 = zero
    rw [aux_main_add_comm]; exact aux_main_add_neg _ P.2)
  mul_comm P Q := Subtype.ext (aux_main_add_comm _ _)

theorem aux_smul_G (g : aux_G) : ∀ n : ℕ, smul n g.1 = (g ^ n).1
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
      rw [pow_succ']
      show add g.1 (smul n g.1) = add g.1 (g ^ n).1
      rw [aux_smul_G g n]

theorem aux_main_smul_onCurve (n : ℕ) (P : Fp × Fp) (hP : OnCurve P) : OnCurve (smul n P) := by
  have := (( (⟨P, hP⟩ : aux_G)) ^ n).2
  rwa [← aux_smul_G ⟨P, hP⟩ n] at this

theorem aux_main_smul_add (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m + n) P = add (smul m P) (smul n P) := by
  have h1 := aux_smul_G ⟨P, hP⟩ (m + n)
  have h2 := aux_smul_G ⟨P, hP⟩ m
  have h3 := aux_smul_G ⟨P, hP⟩ n
  simp only at h1 h2 h3
  rw [h1, h2, h3, pow_add]; rfl

theorem aux_main_smul_mul (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m * n) P = smul m (smul n P) := by
  have e1 := aux_smul_G ⟨P, hP⟩ (m * n)
  have e3 := aux_smul_G ⟨P, hP⟩ n
  have e2 := aux_smul_G ((⟨P, hP⟩ : aux_G) ^ n) m
  show smul (m * n) (⟨P, hP⟩ : aux_G).1 = smul m (smul n (⟨P, hP⟩ : aux_G).1)
  rw [e1, e3, e2, pow_mul']

theorem aux_main_smul_add_point (n : ℕ) (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    smul n (add P Q) = add (smul n P) (smul n Q) := by
  have e1 := aux_smul_G ((⟨P, hP⟩ : aux_G) * ⟨Q, hQ⟩) n
  have e2 := aux_smul_G ⟨P, hP⟩ n
  have e3 := aux_smul_G ⟨Q, hQ⟩ n
  show smul n ((⟨P, hP⟩ * ⟨Q, hQ⟩ : aux_G).1) = add (smul n (⟨P, hP⟩ : aux_G).1) (smul n (⟨Q, hQ⟩ : aux_G).1)
  rw [e1, e2, e3, mul_pow]
  rfl

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- Double-and-add with a fuel bound, evaluated by the kernel. -/
def aux_fast : ℕ → ℕ → Fp × Fp → Fp × Fp → Fp × Fp
  | 0, _, _, acc => acc
  | f + 1, n, P, acc =>
      if n = 0 then acc else aux_fast f (n / 2) (add P P) (if n % 2 = 1 then add acc P else acc)

theorem aux_fast_spec : ∀ (f n : ℕ) (g acc : aux_G), n < 2 ^ f →
    aux_fast f n g.1 acc.1 = (acc * g ^ n).1
  | 0, n, g, acc, h => by
      have : n = 0 := by simpa using h
      subst this; simp [aux_fast]
  | f + 1, n, g, acc, h => by
      unfold aux_fast
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg hn]
        have hlt : n / 2 < 2 ^ f := by
          have : n < 2 * 2 ^ f := by rw [pow_succ] at h; omega
          omega
        have hg : (add g.1 g.1) = (g * g).1 := rfl
        have hgn : g ^ n = (g * g) ^ (n / 2) * g ^ (n % 2) := by
          conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, pow_two]
        by_cases h2 : n % 2 = 1
        · rw [if_pos h2]
          have hacc : add acc.1 g.1 = (acc * g).1 := rfl
          rw [hg, hacc, aux_fast_spec f (n / 2) (g * g) (acc * g) hlt, hgn, h2, pow_one]
          rw [mul_assoc, mul_comm g]
        · rw [if_neg h2, hg, aux_fast_spec f (n / 2) (g * g) acc hlt, hgn]
          have : n % 2 = 0 := by omega
          rw [this, pow_zero, mul_one]

theorem aux_B_G_pow (n : ℕ) : smul n B = ((⟨B, aux_main_B_onCurve⟩ : aux_G) ^ n).1 :=
  aux_smul_G ⟨B, aux_main_B_onCurve⟩ n

theorem aux_L_lt_300 : L < 2 ^ 300 := by unfold L; decide +kernel

theorem aux_kernel_L : aux_fast 300 L B zero = zero := by
  unfold L B; decide +kernel

theorem aux_main_smul_L_B : smul L B = zero := by
  have h := aux_fast_spec 300 L ⟨B, aux_main_B_onCurve⟩ 1 aux_L_lt_300
  have e : (1 : aux_G).1 = zero := rfl
  rw [e] at h
  rw [aux_B_G_pow]
  have h2 : aux_fast 300 L B zero = zero := aux_kernel_L
  have : ((1 : aux_G) * (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ L).1 = zero := by
    rw [← h]; exact h2
  rw [one_mul] at this
  exact this

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_gB_pow_L : (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ L = 1 := by
  apply Subtype.ext
  rw [← aux_B_G_pow]
  exact aux_main_smul_L_B


theorem aux_gB_ne_one : (⟨B, aux_main_B_onCurve⟩ : aux_G) ≠ 1 := by
  intro h
  have h' : B = zero := congrArg Subtype.val h
  revert h'
  unfold B zero; decide +kernel

theorem aux_orderOf_gB : orderOf (⟨B, aux_main_B_onCurve⟩ : aux_G) = L := by
  have hd : orderOf (⟨B, aux_main_B_onCurve⟩ : aux_G) ∣ L := orderOf_dvd_of_pow_eq_one aux_gB_pow_L
  rcases aux_main_L_prime.eq_one_or_self_of_dvd _ hd with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) aux_gB_ne_one
  · exact h

theorem aux_main_smul_B_eq_zero_iff (n : ℕ) : smul n B = zero ↔ L ∣ n := by
  rw [aux_B_G_pow, ← aux_orderOf_gB, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

theorem aux_key (r s k : ℕ) :
    (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ ((r + k * s) % L)
      = (⟨B, aux_main_B_onCurve⟩ : aux_G) ^ r * ((⟨B, aux_main_B_onCurve⟩ : aux_G) ^ s) ^ k := by
  set g : aux_G := ⟨B, aux_main_B_onCurve⟩ with hg
  have h1 : g ^ ((r + k * s) % L) = g ^ (r + k * s) := by
    conv_rhs => rw [← Nat.div_add_mod (r + k * s) L, pow_add, pow_mul, aux_gB_pow_L, one_pow, one_mul]
  rw [h1, pow_add, mul_comm k s, pow_mul]

end JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

theorem aux_main_sign_length (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    (sign H s r M).length = 64 := by
  unfold sign encode encodeScalar
  simp [aux_main_encodePoint_length, aux_length_leBytes]

theorem aux_sign_parts (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    (sign H s r M).take 32 = encode (smul r B) ∧
    (sign H s r M).drop 32 = encodeScalar ((r + H (encode (smul r B) ++ encode (smul s B) ++ M) * s) % L) := by
  have hl : (encode (smul r B)).length = 32 := by
    unfold encode; exact aux_main_encodePoint_length _ _
  unfold sign
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

theorem aux_decode_smul (n : ℕ) : decodePoint (encode (smul n B)) = some (smul n B) :=
  aux_main_decode_encode _ (aux_main_smul_onCurve n B aux_main_B_onCurve)

theorem aux_main_verifiesStrict_sign (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    VerifiesStrict H (encode (smul s B)) M (sign H s r M) := by
  obtain ⟨ht, hd⟩ := aux_sign_parts H s r M
  set k := H (encode (smul r B) ++ encode (smul s B) ++ M) with hk
  have hS : (r + k * s) % L < L := Nat.mod_lt _ (by unfold L; norm_num)
  refine ⟨smul r B, smul s B, (r + k * s) % L, aux_main_sign_length H s r M, ?_, aux_decode_smul s, ?_, ?_⟩
  · rw [ht]; exact aux_decode_smul r
  · rw [hd]; exact aux_main_decodeScalar_encodeScalar _ hS
  · rw [ht]
    rw [← hk]
    have key := aux_key r s k
    have e1 := aux_smul_G (⟨B, aux_main_B_onCurve⟩ : aux_G) ((r + k * s) % L)
    have e2 := aux_smul_G (⟨B, aux_main_B_onCurve⟩ : aux_G) r
    have e3 := aux_smul_G (⟨B, aux_main_B_onCurve⟩ : aux_G) s
    have e4 := aux_smul_G ((⟨B, aux_main_B_onCurve⟩ : aux_G) ^ s) k
    simp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4, key]
    rfl

theorem aux_main_verifies_sign (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    Verifies H (encode (smul s B)) M (sign H s r M) := by
  obtain ⟨ht, hd⟩ := aux_sign_parts H s r M
  set k := H (encode (smul r B) ++ encode (smul s B) ++ M) with hk
  have hS : (r + k * s) % L < L := Nat.mod_lt _ (by unfold L; norm_num)
  refine ⟨smul r B, smul s B, (r + k * s) % L, aux_main_sign_length H s r M, ?_, aux_decode_smul s, ?_, ?_⟩
  · rw [ht]; exact aux_decode_smul r
  · rw [hd]; exact aux_main_decodeScalar_encodeScalar _ hS
  · rw [ht, ← hk]
    have key := aux_key r s k
    set g : aux_G := ⟨B, aux_main_B_onCurve⟩ with hg
    have e1 := aux_smul_G g ((r + k * s) % L)
    have e2 := aux_smul_G g r
    have e3 := aux_smul_G g s
    have e4 := aux_smul_G (g ^ s) k
    have f1 := aux_smul_G (g ^ ((r + k * s) % L)) 8
    have f2 := aux_smul_G (g ^ r) 8
    have f4 := aux_smul_G ((g ^ s) ^ k) 8
    rw [e1, f1, e2, f2, e3, e4, f4, key, mul_pow]
    rfl

theorem aux_main_verifiesStrict_imp (H : List Byte → ℕ) (pk M sig : List Byte)
    (h : VerifiesStrict H pk M sig) : Verifies H pk M sig := by
  obtain ⟨R, A, S, hl, hR, hA, hS, he⟩ := h
  refine ⟨R, A, S, hl, hR, hA, hS, ?_⟩
  have hRc := (aux_main_encode_decode _ _ hR).1
  have hAc := (aux_main_encode_decode _ _ hA).1
  have hkA := aux_main_smul_onCurve (H (sig.take 32 ++ pk ++ M)) A hAc
  rw [he, aux_main_smul_add_point 8 _ _ hRc hkA]

theorem aux_main_verifies_rejects_large_S (H : List Byte → ℕ) (pk M Rb : List Byte)
    (hR : Rb.length = 32) (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    ¬ Verifies H pk M (Rb ++ encodeScalar S) ∧ ¬ VerifiesStrict H pk M (Rb ++ encodeScalar S) := by
  have hd : decodeScalar ((Rb ++ encodeScalar S).drop 32) = none := by
    rw [List.drop_left' hR]; exact aux_main_decodeScalar_noncanonical S h1 h2
  constructor
  · rintro ⟨R, A, S', _, _, _, hS, _⟩
    rw [hd] at hS; cases hS
  · rintro ⟨R, A, S', _, _, _, hS, _⟩
    rw [hd] at hS; cases hS

end JwsEd25519Verify

open JwsEd25519Verify JwsEd25519Curve JwsEd25519Enc

theorem solution (H : List Byte → ℕ) (pk M Rb : List Byte)
    (hR : Rb.length = 32) (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    ¬ Verifies H pk M (Rb ++ encodeScalar S) ∧ ¬ VerifiesStrict H pk M (Rb ++ encodeScalar S) :=
  JwsEd25519Verify.aux_main_verifies_rejects_large_S H pk M Rb hR S h1 h2
