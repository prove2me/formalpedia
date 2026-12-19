-- Prove2me | solution 1 for PrimeGap186.trial_seven_radix_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:24:31.061209+00:00
-- url     : https://prove2.me/submissions/22275c7f-4a04-415c-9fdf-69236d74c370

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_a5.hex_91.Thm_PrimeGap186_trial_radix_two_weighted_convolution
import Theorems.hex_3f.hex_a7.Thm_PrimeGap186_trial_seven_residue_recovery
open MeasureTheory Set PrimeGap186
private lemma squash (p x n : ℕ) :
    (((fun y : ℕ => y*y%p)^[n] x : ℕ) : ZMod p) = (x : ZMod p)^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ,pow_mul,sq]
private lemma params (p x u : ℕ)
    (hx : (fun y : ℕ => y*y%p)^[17] x + 1 ≡ 0 [MOD p])
    (hu : u*262144 ≡ 1 [MOD p]) :
    (x : ZMod p)^(2^17 : ℕ) = -1 ∧ (u:ZMod p)*((2*2^17:ℕ):ZMod p) = 1 := by
  constructor
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,squash] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_mul,Nat.cast_one] at h
    exact h

set_option maxHeartbeats 4800000 in
theorem solution (n : ℕ) (hn : n = 17) (m r v : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range 98264, a e i) * (∑ j ∈ Finset.range 98264, b e j)
    let V := fun p x y u : ℕ =>
      let fw : ℕ → ZMod p → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => ZMod p → (ℕ → ZMod p) → ℕ → ZMod p) (fun _ a _ => a 0)
          (fun n recu x a i => if i < 2^n then
            recu (x^2) (fun j => a j + a (2^n+j)) i else
            recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
      let bw : ℕ → ZMod p → (ℕ → ZMod p) → ℕ → ZMod p :=
        Nat.rec (motive := fun _ => ZMod p → (ℕ → ZMod p) → ℕ → ZMod p) (fun _ a _ => a 0)
          (fun n recu x a i =>
            let j := if i < 2^n then i else i-2^n
            let l := recu (x^2) a j
            let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
            if i < 2^n then l+r else l-r)
      let pad := fun v : ℕ → ℕ => fun j => if j < 98264 then (v j : ZMod p) else 0
      let spec := fun i => ∑ e, (w e : ZMod p) * (fw (n+1) x (pad (a e)) i * fw (n+1) x (pad (b e)) i)
      (u : ZMod p) * bw (n+1) y spec r
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (v : ZMod 2305843009211596801) = V 2305843009211596801 1847831112329951780 1786484268264423053 2305834213118574601 →
    (v : ZMod 2305843009210023937) = V 2305843009210023937 916529243161027967 1826193703243403133 2305834213117001743 →
    (v : ZMod 2305843009208713217) = V 2305843009208713217 1425140121688322610 1567107554112248859 2305834213115691028 →
    (v : ZMod 2305843009202159617) = V 2305843009202159617 2059109982532564674 423779077655014451 2305834213109137453 →
    (v : ZMod 2305843009200586753) = V 2305843009200586753 2080346631511228614 2286446095871989774 2305834213107564595 →
    (v : ZMod 2305843009196916737) = V 2305843009196916737 1462658780448565432 531884531410357615 2305834213103894593 →
    (v : ZMod 2305843009195868161) = V 2305843009195868161 1349052654207561213 457228740356758634 2305834213102846021 →
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro mass V hm hv h0 h1 h2 h3 h4 h5 h6
  have check (p x y u : ℕ)
      (hx : (fun z : ℕ => z*z%p)^[17] x + 1 ≡ 0 [MOD p])
      (hy : x*y ≡ 1 [MOD p]) (hu : u*262144 ≡ 1 [MOD p])
      (h : (v : ZMod p) = V p x y u) :
      (v : ZMod p) = ((∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) : ℕ):ZMod p) := by
    obtain ⟨hroot,hlen⟩ := params p x u hx hu
    have hxy := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
    rw [Nat.cast_mul,Nat.cast_one] at hxy
    refine h.trans ?_
    conv_rhs => simp only [Nat.cast_sum,Nat.cast_mul]
    exact trial_radix_two_weighted_convolution n 98264 m r (x:ZMod p) y u (by rw [hn]; exact hroot) hxy (by rw [hn]; exact hlen)
      (by rw [hn]; decide) hr (fun e => (w e:ZMod p)) (fun e j => (a e j:ZMod p)) (fun e j => (b e j:ZMod p))
  apply trial_seven_residue_recovery 98264 m r v hr w a b hm hv
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check 2305843009211596801 1847831112329951780 1786484268264423053 2305834213118574601 (by decide) (by decide) (by decide) h0
  · exact check 2305843009210023937 916529243161027967 1826193703243403133 2305834213117001743 (by decide) (by decide) (by decide) h1
  · exact check 2305843009208713217 1425140121688322610 1567107554112248859 2305834213115691028 (by decide) (by decide) (by decide) h2
  · exact check 2305843009202159617 2059109982532564674 423779077655014451 2305834213109137453 (by decide) (by decide) (by decide) h3
  · exact check 2305843009200586753 2080346631511228614 2286446095871989774 2305834213107564595 (by decide) (by decide) (by decide) h4
  · exact check 2305843009196916737 1462658780448565432 531884531410357615 2305834213103894593 (by decide) (by decide) (by decide) h5
  · exact check 2305843009195868161 1349052654207561213 457228740356758634 2305834213102846021 (by decide) (by decide) (by decide) h6
