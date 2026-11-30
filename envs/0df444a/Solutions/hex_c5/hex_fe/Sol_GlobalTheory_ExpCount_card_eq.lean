-- Prove2me | solution 1 for GlobalTheory.ExpCount.card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:08.775792+00:00
-- url     : https://prove2.me/submissions/cf33ea95-111d-43a3-a412-ed7b4de830bc

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount
namespace GlobalTheory.ExpCount
theorem _root_.solution (q l' m k : ℕ) (hm : 0 < m) :
    (Finset.univ.filter fun a : Fin (l' + 1) → Fin m => k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) ≡
      ∑ j : Fin (l' + 1), k * q ^ (j : ℕ) * (q ^ (l' + 1)) ^ (a j : ℕ) [MOD (q ^ (l' + 1)) ^ m - 1]).card =
    Nat.card {g : ZMod (l' + 1) → ZMod ((l' + 1) * m) //
      (∀ r, ZMod.castHom (dvd_mul_right (l' + 1) m) (ZMod (l' + 1)) (g r) = r) ∧
      ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod (q ^ ((l' + 1) * m) - 1)) =
        ∑ r, (k : ZMod (q ^ ((l' + 1) * m) - 1)) * (q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ (g r).val} := by
  haveI : NeZero ((l' + 1) * m) := ⟨by positivity⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let ef : Fin (l' + 1) ≃ ZMod (l' + 1) := Equiv.refl _
  have hef : ∀ r : ZMod (l' + 1), ((ef.symm r : Fin (l' + 1)) : ℕ) = r.val := fun r => rfl
  have hef' : ∀ j : Fin (l' + 1), (ef j).val = (j : ℕ) := fun j => rfl
  have hb : ∀ (j : ℕ) (x : ℕ), j < l' + 1 → x < m → j + (l' + 1) * x < (l' + 1) * m := by
    intro j x hj hx
    calc j + (l' + 1) * x < (l' + 1) + (l' + 1) * x := by omega
      _ = (l' + 1) * (x + 1) := by ring
      _ ≤ (l' + 1) * m := Nat.mul_le_mul_left _ hx
  have hkey : ∀ (g : ZMod (l' + 1) → ZMod ((l' + 1) * m)),
      (∀ r, ZMod.castHom (dvd_mul_right (l' + 1) m) (ZMod (l' + 1)) (g r) = r) →
      ∀ r : ZMod (l' + 1), r.val + (l' + 1) * ((g r).val / (l' + 1)) = (g r).val := by
    intro g hg r
    have h := hg r
    rw [ZMod.castHom_apply, ← ZMod.natCast_val] at h
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast] at h2
    rw [← h2, Nat.mod_add_div]
  have hmod : (q ^ (l' + 1)) ^ m - 1 = q ^ ((l' + 1) * m) - 1 := by rw [← pow_mul]
  refine Nat.card_congr
    { toFun := fun a => ⟨fun r => ((r.val + (l' + 1) * (a.1 (ef.symm r)).val : ℕ) : ZMod ((l' + 1) * m)), ?_, ?_⟩
      invFun := fun g => ⟨fun j => ⟨(g.1 (ef j)).val / (l' + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos l')).2 (lt_of_lt_of_eq (ZMod.val_lt _) (mul_comm _ _))⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  · rcases a with ⟨a, ha⟩
    rw [hmod] at ha
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 ha
    have hv : ∀ r : ZMod (l' + 1), (((r.val + (l' + 1) * (a (ef.symm r)).val : ℕ) : ZMod ((l' + 1) * m))).val
        = r.val + (l' + 1) * (a (ef.symm r)).val := fun r =>
      ZMod.val_cast_of_lt (hb _ _ (ZMod.val_lt r) (a (ef.symm r)).isLt)
    simp only [hv]
    rw [h]; push_cast
    rw [← Equiv.sum_comp ef.symm (fun j : Fin (l' + 1) => (k : ZMod (q ^ ((l' + 1) * m) - 1)) *
      (q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ (j : ℕ) * ((q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ (l' + 1)) ^ (a j : ℕ))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add (q : ZMod (q ^ ((l' + 1) * m) - 1)) r.val, hef, mul_assoc, ← pow_mul]
  · rcases g with ⟨g, hg1, hg2⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    show ((k * ∑ i ∈ Finset.range (l' + 1), q ^ (m * i) : ℕ) : ZMod ((q ^ (l' + 1)) ^ m - 1)) =
      ((∑ j : Fin (l' + 1), k * q ^ (j : ℕ) * (q ^ (l' + 1)) ^ ((g (ef j)).val / (l' + 1)) : ℕ) : ZMod ((q ^ (l' + 1)) ^ m - 1))
    rw [hmod, hg2]; push_cast
    rw [← Equiv.sum_comp ef (fun r : ZMod (l' + 1) => (k : ZMod (q ^ ((l' + 1) * m) - 1)) *
      (q : ZMod (q ^ ((l' + 1) * m) - 1)) ^ (g r).val)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_assoc, ← pow_add, ← hef' j, hkey g hg1 (ef j)]
  · intro a
    apply Subtype.ext; funext j; apply Fin.ext
    show ((((ef j).val + (l' + 1) * (a.1 (ef.symm (ef j))).val : ℕ) : ZMod ((l' + 1) * m))).val / (l' + 1)
      = (a.1 j).val
    rw [Equiv.symm_apply_apply, ZMod.val_cast_of_lt (hb _ _ (ZMod.val_lt _) (a.1 j).isLt),
      Nat.add_mul_div_left _ _ (Nat.succ_pos l'), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]
  · intro g
    apply Subtype.ext; funext r
    show ((r.val + (l' + 1) * ((g.1 (ef (ef.symm r))).val / (l' + 1)) : ℕ) : ZMod ((l' + 1) * m)) = g.1 r
    rw [Equiv.apply_symm_apply, hkey g.1 g.2.1 r, ZMod.natCast_zmod_val]
end GlobalTheory.ExpCount
