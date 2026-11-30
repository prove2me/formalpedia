-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.tape_bits_uniform_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:57.276196+00:00
-- url     : https://prove2.me/submissions/b4c875ea-df7a-4756-9d68-09d2cb3ae38f

import Mathlib
import Definitions.hex_97.hex_9b.Def_SubsetSumPartialMatch_SubsetSum_Hash
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits

namespace SubsetSumPartialMatch.SubsetSum
namespace TapeProb

/-- Bits to a number as an equivalence onto `Fin (2^u)`. -/
def bitsEquiv (u : ℕ) : (Fin u → Bool) ≃ Fin (2 ^ u) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma bitsEquiv_val {u : ℕ} (b : Fin u → Bool) : ((bitsEquiv u b : Fin (2 ^ u)) : ℕ) = bitsToNat b := by
  simp only [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, bitsToNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  show ((finTwoEquiv.symm (b i) : Fin 2) : ℕ) = (b i).toNat
  cases b i <;> rfl

lemma bitsToNat_lt {u : ℕ} (b : Fin u → Bool) : bitsToNat b < 2 ^ u := by
  rw [← bitsEquiv_val]; exact (bitsEquiv u b).2

lemma bitsToNat_inj {u : ℕ} {b b' : Fin u → Bool} (h : bitsToNat b = bitsToNat b') : b = b' := by
  apply (bitsEquiv u).injective
  apply Fin.ext
  rw [bitsEquiv_val, bitsEquiv_val, h]

lemma bitsToNat_surj {u : ℕ} {x : ℕ} (hx : x < 2 ^ u) : ∃ b : Fin u → Bool, bitsToNat b = x := by
  refine ⟨(bitsEquiv u).symm ⟨x, hx⟩, ?_⟩
  rw [← bitsEquiv_val, Equiv.apply_symm_apply]

open Classical in
theorem tape_bits_uniform_pair (u : ℕ) (E : ℕ → ℕ → Prop) :
    ((Finset.univ.filter fun b : Fin (2 * u) → Bool => E (decodeAlpha b) (decodeBeta b)).card : ℝ) /
        2 ^ (2 * u) = hashProb (2 ^ u) E := by
  unfold hashProb
  have hcard : (Finset.univ.filter fun b : Fin (2 * u) → Bool => E (decodeAlpha b) (decodeBeta b)).card
      = ((Finset.range (2 ^ u) ×ˢ Finset.range (2 ^ u)).filter fun ab => E ab.1 ab.2).card := by
    apply Finset.card_bij (fun b _ => (decodeAlpha b, decodeBeta b))
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨bitsToNat_lt _, bitsToNat_lt _⟩, hb⟩
    · intro b _ b' _ h
      simp only [Prod.mk.injEq] at h
      have h1 := bitsToNat_inj h.1
      have h2 := bitsToNat_inj h.2
      funext k
      by_cases hk : (k : ℕ) < u
      · have := congrFun h1 ⟨k, hk⟩
        simpa using this
      · have := congrFun h2 ⟨k - u, by omega⟩
        have e : (⟨u + (k - u), by omega⟩ : Fin (2 * u)) = k := Fin.ext (by simp; omega)
        simpa [e] using this
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨h1, h2⟩, hE⟩ := hp
      obtain ⟨a, ha⟩ := bitsToNat_surj h1
      obtain ⟨c, hc⟩ := bitsToNat_surj h2
      let b : Fin (2 * u) → Bool := fun k =>
        if hk : (k : ℕ) < u then a ⟨k, hk⟩ else c ⟨k - u, by omega⟩
      have hda : decodeAlpha b = p.1 := by
        rw [← ha]; unfold decodeAlpha; congr 1; funext i; simp [b, i.2]
      have hdb : decodeBeta b = p.2 := by
        rw [← hc]; unfold decodeBeta; congr 1; funext i; simp [b]
      refine ⟨b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hda, hdb]; exact hE
      · rw [hda, hdb]
  rw [hcard]
  congr 1
  push_cast
  ring

end TapeProb
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum in
open Classical in
theorem solution (u : ℕ) (E : ℕ → ℕ → Prop) :
    ((Finset.univ.filter fun b : Fin (2 * u) → Bool => E (decodeAlpha b) (decodeBeta b)).card : ℝ) /
        2 ^ (2 * u) = hashProb (2 ^ u) E :=
  TapeProb.tape_bits_uniform_pair u E
