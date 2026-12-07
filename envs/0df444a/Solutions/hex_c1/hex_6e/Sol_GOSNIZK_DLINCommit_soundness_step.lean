-- Prove2me | solution 1 for GOSNIZK.DLINCommit.soundness_step
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:20:04.314413+00:00
-- url     : https://prove2.me/submissions/a5e0ebf8-aef2-43c7-af19-c4492f585fd2

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties

set_option autoImplicit false

namespace GOSSS
open GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

section generic
variable {H : Type*} [CommGroup H] [Fintype H] {p : ℕ}

lemma pv_add [NeZero p] (hc : Fintype.card H = p) (x : H) (a b : ZMod p) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  have h : x ^ ((a.val + b.val) % p) = x ^ (a.val + b.val) := by
    have := pow_mod_card x (a.val + b.val); rwa [hc] at this
  rw [ZMod.val_add, h, pow_add]

lemma pv_mul (hc : Fintype.card H = p) (x : H) (a b : ZMod p) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  have h : x ^ ((a.val * b.val) % p) = x ^ (a.val * b.val) := by
    have := pow_mod_card x (a.val * b.val); rwa [hc] at this
  rw [ZMod.val_mul, h, pow_mul]

lemma pv_inv [NeZero p] (hc : Fintype.card H = p) (x : H) (a : ZMod p) :
    (x ^ a.val)⁻¹ = x ^ (-a).val := by
  rw [inv_eq_iff_mul_eq_one, pv_add hc, add_neg_cancel, ZMod.val_zero, pow_zero]

lemma pv_inj [NeZero p] (hc : Fintype.card H = p) {x : H} (hx : ∀ y : H, y ∈ Subgroup.zpowers x)
    {a b : ZMod p} (h : x ^ a.val = x ^ b.val) : a = b := by
  have ho : orderOf x = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card, hc]
  rw [pow_inj_mod, ho, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h
  exact ZMod.val_injective _ h
end generic

lemma e_pow (S : DLINSetup G GT) (a b : ZMod S.p) :
    S.e (S.g ^ a.val) (S.g ^ b.val) = (S.e S.g S.g) ^ (a * b).val := by
  rw [map_pow, map_pow, MonoidHom.pow_apply, pv_mul S.card_GT]

lemma e_g_pow (S : DLINSetup G GT) (b : ZMod S.p) :
    S.e S.g (S.g ^ b.val) = (S.e S.g S.g) ^ b.val := by
  rw [map_pow]


lemma rep (S : DLINSetup G GT) (y : G) : ∃ a : ZMod S.p, y = S.g ^ a.val := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (S.hg y)
  refine ⟨(k : ZMod S.p), ?_⟩
  rw [← hk, ← zpow_natCast, ZMod.val_intCast]
  have ho : orderOf S.g = S.p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers S.hg, Nat.card_eq_fintype_card, S.card_G]
  rw [← ho, zpow_mod_orderOf]

lemma rep_mul (S : DLINSetup G GT) (x a : ZMod S.p) (hx : x ≠ 0) : ∃ b : ZMod S.p, a = x * b :=
  ⟨a / x, by field_simp⟩

lemma step (S : DLINSetup G GT) (ck : CommitKey G) (xk : ZMod S.p × ZMod S.p × ZMod S.p)
    (hck : S.IsBindingKey ck xk) (c : G × G × G) (π : Proof01 G) (hV : S.V01 ck c π) :
    (S.IsLinearTuple ck.f ck.h S.g c ∨
        S.IsLinearTuple ck.f ck.h S.g (c.1 * ck.u⁻¹, c.2.1 * ck.v⁻¹, c.2.2 * ck.w⁻¹)) ∧
      ((∃ r s : ZMod S.p, c = S.com ck 0 r s) ∨
        (∃ r s : ZMod S.p, c * S.com ck (-1) 0 0 = S.com ck 0 r s)) := by
  obtain ⟨x, y, z⟩ := xk
  obtain ⟨hx, hy, hz, ru, sv, rfl⟩ := hck
  have hG := S.card_G
  have hT := S.card_GT
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨π11, π12, π13, π21, π22, π23⟩ := π
  obtain ⟨a1, rfl⟩ := rep S c1
  obtain ⟨a2, rfl⟩ := rep S c2
  obtain ⟨a3, rfl⟩ := rep S c3
  obtain ⟨p11, rfl⟩ := rep S π11
  obtain ⟨p12, rfl⟩ := rep S π12
  obtain ⟨p13, rfl⟩ := rep S π13
  obtain ⟨p21, rfl⟩ := rep S π21
  obtain ⟨p22, rfl⟩ := rep S π22
  obtain ⟨p23, rfl⟩ := rep S π23
  obtain ⟨P, rfl⟩ := rep_mul S x a1 hx
  obtain ⟨Q, rfl⟩ := rep_mul S y a2 hy
  obtain ⟨M11, rfl⟩ := rep_mul S x p11 hx
  obtain ⟨M21, rfl⟩ := rep_mul S x p21 hx
  obtain ⟨M12, rfl⟩ := rep_mul S y p12 hy
  obtain ⟨M22, rfl⟩ := rep_mul S y p22 hy
  simp only [DLINSetup.V01, DLINSetup.bindingKey, pv_mul hG, pv_add hG, pv_inv hG, e_pow, e_g_pow,
    pv_add hT] at hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have f1 := pv_inj hT S.he v1
  have f2 := pv_inj hT S.he v2
  have f3 := pv_inj hT S.he v3
  have f4 := pv_inj hT S.he v4
  have f5 := pv_inj hT S.he v5
  have f6 := pv_inj hT S.he v6
  have hxx : x * x ≠ 0 := mul_ne_zero hx hx
  have hyy : y * y ≠ 0 := mul_ne_zero hy hy
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  -- r0 = P, s0 = Q, t0 = a3, r1 = P - ru, s1 = Q - sv, t1 = a3 - (ru+sv+z)
  have E1 : M11 = P * (P - ru) := by
    apply mul_left_cancel₀ hxx; linear_combination f1
  have E2 : M22 = Q * (Q - sv) := by
    apply mul_left_cancel₀ hyy; linear_combination f3
  have E3 : p13 + p23 = a3 * (a3 - (ru + sv + z)) := by linear_combination f5
  have E4 : M12 + M21 = P * (Q - sv) + Q * (P - ru) := by
    apply mul_left_cancel₀ hxy; linear_combination f2
  have E5 : p13 + (M11 + M21) = P * (a3 - (ru + sv + z)) + a3 * (P - ru) := by
    apply mul_left_cancel₀ hx; linear_combination f4
  have E6 : p23 + (M12 + M22) = Q * (a3 - (ru + sv + z)) + a3 * (Q - sv) := by
    apply mul_left_cancel₀ hy; linear_combination f6
  have key : (a3 - P - Q) * ((a3 - (ru + sv + z)) - (P - ru) - (Q - sv)) = 0 := by
    linear_combination (-1 : ZMod S.p) * E3 + E5 + E6 - E1 - E4 - E2
  -- the two commitments
  have hlin0 : a3 = P + Q → S.IsLinearTuple (S.g ^ x.val) (S.g ^ y.val) S.g
      (S.g ^ (x * P).val, S.g ^ (y * Q).val, S.g ^ a3.val) := by
    intro h; exact ⟨P, Q, by simp only [pv_mul hG, h]⟩
  have hcom0 : a3 = P + Q → ∃ r s : ZMod S.p, (S.g ^ (x * P).val, S.g ^ (y * Q).val, S.g ^ a3.val) =
      S.com (S.bindingKey x y ru sv z) 0 r s := by
    intro h
    refine ⟨P, Q, ?_⟩
    simp only [DLINSetup.com, DLINSetup.bindingKey, pv_mul hG, pv_add hG, ZMod.val_zero, pow_zero,
      one_mul, h]
  rcases mul_eq_zero.mp key with h | h
  · have h' : a3 = P + Q := by linear_combination h
    exact ⟨Or.inl (hlin0 h'), Or.inl (hcom0 h')⟩
  · have h' : a3 - (ru + sv + z) = (P - ru) + (Q - sv) := by linear_combination h
    refine ⟨Or.inr ⟨P - ru, Q - sv, ?_⟩, Or.inr ⟨P - ru, Q - sv, ?_⟩⟩
    · simp only [DLINSetup.bindingKey, pv_mul hG, pv_inv hG, pv_add hG, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> (congr 2) <;> first | linear_combination h' | linear_combination -h' | ring
    · have hm1 : ∀ v : G, v ^ (-1 : ZMod S.p).val = v⁻¹ := by
        intro v
        have : v = v ^ (1 : ZMod S.p).val := by
          have : Fact (1 < S.p) := ⟨S.hp.one_lt⟩
          rw [ZMod.val_one, pow_one]
        conv_rhs => rw [this]
        rw [pv_inv hG]
      simp only [DLINSetup.com, DLINSetup.bindingKey, hm1, ZMod.val_zero, pow_zero, mul_one, one_mul,
        add_zero, Prod.mk_mul_mk, pv_mul hG, pv_inv hG, pv_add hG, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> (congr 2) <;> first | linear_combination h' | linear_combination -h' | ring

end GOSSS

open GOSNIZK.DLINCommit in
theorem solution {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]
    (S : DLINSetup G GT) (ck : CommitKey G) (xk : ZMod S.p × ZMod S.p × ZMod S.p)
    (hck : S.IsBindingKey ck xk) (c : G × G × G) (π : Proof01 G) (hV : S.V01 ck c π) :
    (S.IsLinearTuple ck.f ck.h S.g c ∨
        S.IsLinearTuple ck.f ck.h S.g (c.1 * ck.u⁻¹, c.2.1 * ck.v⁻¹, c.2.2 * ck.w⁻¹)) ∧
      ((∃ r s : ZMod S.p, c = S.com ck 0 r s) ∨
        (∃ r s : ZMod S.p, c * S.com ck (-1) 0 0 = S.com ck 0 r s)) :=
  GOSSS.step S ck xk hck c π hV
