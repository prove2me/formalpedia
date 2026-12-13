-- Prove2me | solution 1 for EntanglementCost.explicit_preparation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T17:51:32.979912+00:00
-- url     : https://prove2.me/submissions/a3855982-a4c0-49a3-8483-0c7ec9213bdc

import Definitions.hex_92.hex_57.Def_ECPair
import Definitions.hex_94.hex_e5.Def_ECBell
import Definitions.hex_1e.hex_79.Def_ECPenalty
import Definitions.hex_85.hex_77.Def_ECRates
import Definitions.hex_28.hex_4e.Def_ECOrbit
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/- EntanglementCost.Balance -/
section
/-! The arithmetic in (8) and (10), independent of the information-theoretic estimates. -/

namespace EntanglementCost
theorem margin_rounded {p m u v d a b : ℝ} (hp : 0 < p) (hm : 2*p ≤ m)
    (hlog : 336 ≤ Real.log p) (hd : 0 ≤ d)
    (hl : u ≤ a) (hr : v ≤ b) (h : 64*m*Real.log p/p ≤ u+v-d) :
    (⌈d⌉₊ : ℝ) ≤ a+b-m/(2*p) ∧ m/p ≤ u+v-d := by
  have h₁ : 2 ≤ m/p := (le_div_iff₀ hp).mpr hm
  have h₂ : 2*(m/p) ≤ u+v-d := by
    refine le_trans ?_ h
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by linarith only [hm,hp] : 0 ≤ m), hm, hp]
  rw [show m/(2*p) = m/p/2 by ring]
  constructor <;> linarith only [Nat.ceil_lt_add_one hd, hl, hr, h₁, h₂]

end EntanglementCost
end

/- EntanglementCost.RateBudget -/
section
/-! Reserve room for the two moment estimates, the fixed-size correction and rounding. -/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity DeterministicCatalogue
variable {p m w : ℕ} [Fact p.Prime]

theorem rounded_gap {r : ℕ} {a b : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (hm : 2*p ≤ m) (hr : 0 < r)
    (h : 64*m*Real.log p/p ≤ a+b-Scalar.log2 r) :
    (Nat.clog 2 r:ℝ) ≤ a+b-m/(2*p) := by
  have hd : 0 ≤ Scalar.log2 r := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hr : 1 ≤ (r:ℝ))) (Real.log_pos one_lt_two).le
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : Nat.clog 2 r = ⌈Scalar.log2 r⌉₊ := by
    simpa [Real.logb,Scalar.log2] using (Real.natCeil_logb_natCast 2 r).symm
  rw [he]
  exact (margin_rounded hp (by exact_mod_cast hm) big hd le_rfl le_rfl h).1

end EntanglementCost.Masks
end
end

/- EntanglementCost.OffsetLog -/
section
/-! The logarithm approximated by the signed, integer-only offset. -/
noncomputable section
namespace EntanglementCost.Offset
open Nonadditivity Masks Entropy
variable {p m : ℕ} [Fact p.Prime]

theorem den_pos (p : ℕ) [Fact p.Prime] : 0 < denominator p :=
  Nat.mul_pos (pow_pos (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) _)
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)

theorem num_pos (p : ℕ) [Fact p.Prime] : 0 < numerator p :=
  Nat.add_pos_left (den_pos p) _

theorem ratio (q : QualitativeParameters.Bounds p) :
    1+q.k*q.u^2 = (numerator p:ℝ)/denominator p := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hk : (0:ℝ) < Nat.sqrt p := by exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have h1 := sub_pos.mpr hp
  rw [q.k_eq,q.u_eq,q.root_eq,numerator,denominator]
  push_cast [Nat.cast_sub (Nat.sqrt_le_self p), Nat.cast_sub (Fact.out : p.Prime).one_le]
  field_simp

theorem log_ratio (q : QualitativeParameters.Bounds p) :
    2 * Masks.ceiling q = Real.log (numerator p) - Real.log (denominator p) := by
  unfold Masks.ceiling
  rw [ratio q,Real.log_div (by exact_mod_cast (num_pos p).ne') (by exact_mod_cast (den_pos p).ne')]
  ring

theorem formula (q : QualitativeParameters.Bounds p) (m : ℕ) (hm : Even m)
    (hr : 0 < jointRank p m) :
    Scalar.log2 (upper p m) - Scalar.log2 (lower p m) =
      Scalar.log2 (jointRank p m) -
      2 * ((Real.log (Fintype.card (Fin m → (ZMod p)ˣ)) +
        Real.log (Fintype.card (Fin (p^(m/2)))) - m * Masks.ceiling q) / Real.log 2) := by
  have hp := (Fact.out : p.Prime).pos
  have hp1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hn := num_pos p
  have hd := den_pos p
  have hhalf : (m:ℝ) = 2 * ((m/2 : ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hm.two_dvd).symm
  simp only [Scalar.log2,upper,lower,Fintype.card_fun,Fintype.card_fin,ZMod.card_units,
    Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  rw [← sub_div,← mul_div_assoc,← sub_div]
  congr 1
  linarith only [congrArg (fun x : ℝ => x*Real.log p) hhalf,
    congrArg (fun x : ℝ => m*x) (log_ratio q)]

end EntanglementCost.Offset
end
end

/- EntanglementCost.Calibration -/
section
/-! Use the second channel's scalar rate to set the offset, without either entanglement cost. -/
noncomputable section
namespace EntanglementCost.Offset
open Nonadditivity Entropy Channels ActualConsequences DeterministicCatalogue DeterministicFrequency
open Masks
variable {p m w : ℕ} [Fact p.Prime]

def estimate (q : QualitativeParameters.Bounds p) (m : ℕ) :=
  (Real.log (Fintype.card (Fin m → (ZMod p)ˣ)) +
    Real.log (Fintype.card (Fin (p^(m/2)))) - m * Masks.ceiling q) / Real.log 2

theorem gains (q : QualitativeParameters.Bounds p) (big : 336 ≤ Real.log (p:ℝ))
    (hm : Even m) (size : 2*p ≤ m) (hr : 0 < jointRank p m)
    {a b c : ℝ} (hc : c ≤ Scalar.log2 (jointRank p m))
    (ha : 64*m*Real.log p/p ≤ a + estimate q m - Scalar.log2 (jointRank p m))
    (hb : estimate q m - (m:ℝ)/p ≤ b) :
    2*(m/(4*(p:ℝ))) ≤ 2*a - c - (pairs p m:ℝ) ∧
    2*(m/(4*(p:ℝ))) ≤ 2*b - c + (pairs p m:ℝ) := by
  have e := abs_le.mp (offset_error p m)
  rw [formula q m hm hr] at e
  unfold estimate at ha hb
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 2 ≤ (m:ℝ)/p := (le_div_iff₀ hp).mpr (by exact_mod_cast size)
  have hu := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (m:ℝ)/p)
  simp only [div_eq_mul_inv,mul_inv_rev] at ha hb hs hu e ⊢
  constructor <;> linarith only [e,hc,ha,hb,hs,hu]

end EntanglementCost.Offset
end
end

/- EntanglementCost.Catalogue.Individual -/
section
/-! Bound the rate of either channel separately. The exceptional blocks
are removed only in the proof. Both physical channels use the full list. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue ActualConsequences Operational RegularizedHolevo
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

theorem rate_nonneg (T : FiniteQuantumChannel) (r : ℕ) :
    0 ≤ normalizedPowerHolevo T.channel r :=
  div_nonneg (positiveTensorPower T.channel r).holevoBits_nonneg (by positivity)

theorem rate_charge (big : 336 ≤ Real.log (p:ℝ)) (q : QualitativeParameters.Bounds p)
    (size : sharpThresholdSize p ≤ 2*H)
    (wide : 64*p*Real.log p ≤ Real.sqrt (2*halfWidth p H:ℕ))
    (f : WeylBlock p → FiniteQuantumChannel)
    (dim : ∀ xs : List (WeylBlock p), Fintype.card (channelProduct (xs.map f)).Input ≤
      p ^ (xs.map WeylBlock.size).sum)
    (R : ℝ) (r : ℕ)
    (good : ∀ (n : ℕ), 0 < n → ∀ A : Fin n → Form (ZMod p) (2*halfWidth p H),
      (∀ j, CurrentPasses q.u q.l (upper p (A j))) →
      normalizedPowerHolevo (channelProduct
        ((List.ofFn fun j => (⟨halfWidth p H,A j⟩ : WeylBlock p)).map f)).channel r *
          Real.log 2 ≤ ((n*(2*halfWidth p H):ℕ):ℝ) *
            (R + 4*Real.log p / Real.sqrt (2*halfWidth p H:ℕ))) :
    normalizedPowerHolevo (channelProduct ((orderedBlocks p H).map f)).channel r *
      Real.log 2 ≤ ((2*H:ℕ):ℝ) * (R + Real.log 2/p) := by
  let bad := currentBlockBad (p:=p) q.u q.l
  let xs := orderedBlocks p H
  let T := channelProduct ((xs.filter bad).map f)
  let G := channelProduct ((xs.filter (fun x => !bad x)).map f)
  have width := selected_current_width big size
  have hw : 1 < halfWidth p H := by have := (wide_width_scale big width).2.2; omega
  have ha : q.u ∈ Set.Icc 0 1 := ⟨q.u_pos.le,q.u_lt_one.le⟩
  have hl := Masks.retention q
  obtain ⟨hm,count⟩ := current_exceptional_fraction big size ha hl
  have g := current_good_positive big size ha hl
  obtain ⟨n,A,he,pass,ns⟩ := current_presentation H hw q.u q.l
  have part : (currentKept p H q.u q.l:ℝ) + currentExceptional p H q.u q.l = ((2*H:ℕ):ℝ) := by
    exact_mod_cast current_partition p H q.u q.l
  have hn : 0 < n := by by_contra! empty; simp [show n = 0 by omega] at ns; omega
  have kept := good n hn A pass
  rw [← he,ns] at kept
  have upper : Real.log (Fintype.card T.Input) ≤ currentExceptional p H q.u q.l * Real.log p := by
    have d := dim (xs.filter bad)
    rw [show ((xs.filter bad).map WeylBlock.size).sum = _ from current_filtered_size H hw q.u q.l] at d
    have h := Real.log_le_log (by positivity : 0 < (Fintype.card T.Input:ℝ)) (Nat.cast_le.mpr d)
    rwa [Nat.cast_pow,Real.log_pow] at h
  apply individual_charge big wide (Nat.cast_pos.mpr g) (Nat.cast_nonneg _) part
    ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp count)
    (mul_nonneg (rate_nonneg G r) Scalar.log_two_pos.le) kept
  have err := mul_le_mul_of_nonneg_right (ordered_rate_le_good_input xs f bad r) Scalar.log_two_pos.le
  rw [add_mul,QIT.log2,mul_assoc 2,div_mul_cancel₀ _ Scalar.log_two_pos.ne'] at err
  exact err.trans (add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left upper (by norm_num)))

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Rates -/
section
/-! Specialization to the two full catalogue products. We keep the
separate bounds to choose a Bell-pair offset from p and the width. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue ActualConsequences Operational RegularizedHolevo
open scoped Classical
variable {p H : ℕ} [Fact p.Prime] (two : (2 : ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)

theorem input_bounds (xs : List (WeylBlock p)) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    Fintype.card (maskProduct xs two l lo hi).Input ≤ p^(xs.map WeylBlock.size).sum ∧
    Fintype.card (dilationProduct xs two).Input ≤ p^(xs.map WeylBlock.size).sum := by
  have h := (product_dimensions xs two l lo hi).1
  rw [Fintype.card_prod] at h
  rw [← h]
  exact ⟨Nat.le_mul_of_pos_right _ Fintype.card_pos,Nat.le_mul_of_pos_left _ Fintype.card_pos⟩

theorem mask_capacity (big : 336 ≤ Real.log (p:ℝ))
    (size : sharpThresholdSize p ≤ 2*H)
    (wide : 64*p*Real.log p ≤ Real.sqrt (2*halfWidth p H:ℕ)) :
    let l := Masks.retention q
    (maskProduct (orderedBlocks p H) two q.l l.1 l.2).regularizedHolevo * Real.log 2 ≤
      ((2*H:ℕ):ℝ) * (q.l*q.theta - Masks.ceiling q - Real.log 2*sharpShortfall p + Real.log 2/p) := by
  intro l
  apply Dilation.cap_of_block_bounds
  intro r
  apply rate_charge big q size wide (fun a => a.mask two q.l l.1 l.2)
    (fun xs => (input_bounds two xs q.l l.1 l.2).1)
  intro n hn A pass
  have h := mul_le_mul_of_nonneg_right
    (wide_passing_mask_rate two q big (selected_current_width big size) hn A pass r) Scalar.log_two_pos.le
  refine h.trans_eq ?_
  simp only [QIT.log2,Masks.ceiling,q.k_eq,q.theta_eq,q.root_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [Scalar.log_two_pos.ne']
  ring

theorem partner_capacity (big : 336 ≤ Real.log (p:ℝ))
    (size : sharpThresholdSize p ≤ 2*H)
    (wide : 64*p*Real.log p ≤ Real.sqrt (2*halfWidth p H:ℕ)) :
    (dilationProduct (orderedBlocks p H) two).regularizedHolevo * Real.log 2 ≤
      ((2*H:ℕ):ℝ) * (Masks.ceiling q + Real.log 2/p) := by
  apply Dilation.cap_of_block_bounds
  intro r
  apply rate_charge big q size wide (fun a => a.dilation two)
    (fun xs => (input_bounds two xs 0 le_rfl zero_le_one).2)
  intro n _ A pass
  have hw : 0 < halfWidth p H := by
    have := (wide_width_scale big (selected_current_width big size)).2.2
    omega
  have h := mul_le_mul_of_nonneg_right
    (sharp_dilation_rate two q hw A (fun j => (pass j).1) r) Scalar.log_two_pos.le
  refine h.trans_eq ?_
  simp only [QIT.log2,Masks.ceiling,q.k_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [Scalar.log_two_pos.ne']

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Split -/
section
/-! Splitting a flat channel into two consecutive channels permutes
the bases of the public output and the environment. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue ActualConsequences Operational
open scoped Matrix Kronecker
variable {p m n : ℕ} [Fact p.Prime]

def splitOut (m n : ℕ) (X D E : Type) :
    ((Fin (m+n) → X) × D × E) ≃ ((Fin m → X) × D) × ((Fin n → X) × E) :=
  ((cut m n X).prodCongr (Equiv.refl _)).trans (Equiv.prodProdProdComm _ _ _ _)

def splitEnv (m n : ℕ) (X Y : Type) :
    ((Fin (m+n) → X) × (Fin (m+n) → Y)) ≃
    ((Fin m → X) × (Fin m → Y)) × ((Fin n → X) × (Fin n → Y)) :=
  ((cut m n X).prodCongr (cut m n Y)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem split_entry {X : Type} [DecidableEq X] (a b : Fin (m+n) → X)
    {w r s : ℝ} (eq : w = r*s) (pos : 0 ≤ r) (x y : ℂ) :
    let f := cut m n X
    (if a = b then (Real.sqrt w : ℂ) * (x*y) else 0) =
    (if (f a).1 = (f b).1 then (Real.sqrt r : ℂ) * x else 0) *
      (if (f a).2 = (f b).2 then (Real.sqrt s : ℂ) * y else 0) := by
  intro f
  have iff : (f a).2 = (f b).2 ∧ (f a).1 = (f b).1 ↔ a = b :=
    and_comm.trans (Prod.ext_iff.symm.trans f.injective.eq_iff)
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,iff,eq,Real.sqrt_mul pos,
    Complex.ofReal_mul,mul_mul_mul_comm _ _ x y]

variable (R T : Register p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
def bernoulli := FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi R.S.U)
def partner := FiniteQuantumChannel.ofKraus
  (Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) R.S.U)

def splitMask : Relabel (bernoulli (appendBlock R T) l lo hi)
    (tensorChannel (bernoulli R l lo hi) (bernoulli T l lo hi)) where
  i := Equiv.refl _
  o := splitOut R.width T.width Bool R.D T.D
  k := cut R.width T.width (Bool × ZMod p)
  entries k a b := by
    obtain ⟨v,x⟩ := a
    let f := cut R.width T.width (Bool × ZMod p)
    let mass (c : Bool × ZMod p) := (if c.1 then l else 1-l)/(p:ℝ)
    let u (c : Bool × ZMod p) : ZMod p := if c.1 then 0 else c.2
    have eq : (∏ i, mass (k i)) =
        (∏ i, mass ((f k).1 i)) * ∏ i, mass ((f k).2 i) := by
      refine ((finSumFinEquiv (m:=R.width) (n:=T.width)).prod_comp
        (fun i => mass (k i))).symm.trans ?_
      rw [Fintype.prod_sum_type]
      rfl
    have pos : 0 ≤ ∏ i, mass ((f k).1 i) :=
      Finset.prod_nonneg fun i _ => div_nonneg (by split <;> linarith) (by positivity)
    change (Flagged.maskChannel l lo hi (appendBlock R T).S.U).kraus k (v,x) b =
      (Flagged.maskChannel l lo hi R.S.U).kraus (f k).1 ((cut R.width T.width _ v).1,x.1) b.1 *
      (Flagged.maskChannel l lo hi T.S.U).kraus (f k).2 ((cut R.width T.width _ v).2,x.2) b.2
    simp only [Flagged.maskChannel,Flagged.independentChannel,TensorFlags.flagged_kraus]
    erw [TensorFlags.flagged_kraus]
    exact split_entry (m:=R.width) (n:=T.width) (Prod.fst ∘ k) v eq pos
      ((R.S.U (u ∘ (f k).1)).val x.1 b.1) ((T.S.U (u ∘ (f k).2)).val x.2 b.2)

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Dilation -/
section
/-! Relabeling the joint list of multipliers and hidden interval indices. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue ActualConsequences Operational
open scoped Matrix Kronecker ComplexConjugate
variable {p : ℕ} [Fact p.Prime] (R T : Register p)

def splitPartner : Relabel (partner (appendBlock R T))
    (tensorChannel (partner R) (partner T)) where
  i := Equiv.refl _
  o := splitOut R.width T.width (ZMod p)ˣ R.D T.D
  k := splitEnv R.width T.width (ZMod p)ˣ (Fin (Nat.sqrt p))
  entries k a b := by
    obtain ⟨A,u⟩ := k
    obtain ⟨C,x⟩ := a
    let h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    let F := cut R.width T.width (ZMod p)ˣ
    let H := cut R.width T.width (Fin (Nat.sqrt p))
    let mass (n : ℕ) :=
      ((Fintype.card ((Fin n → (ZMod p)ˣ) × (Fin n → Fin (Nat.sqrt p)))):ℝ)⁻¹
    have eq : mass (R.width+T.width) = mass R.width * mass T.width := by
      unfold mass
      rw [Fintype.card_congr (splitEnv R.width T.width (ZMod p)ˣ (Fin (Nat.sqrt p))),
        Fintype.card_prod,Nat.cast_mul,mul_inv]
    have pos : 0 ≤ mass R.width := by unfold mass; positivity
    change (Dilation.partner h (appendBlock R T).S.U).kraus (A,u) (C,x) b =
      (Dilation.partner h R.S.U).kraus ((F A).1,(H u).1) ((F C).1,x.1) b.1 *
      (Dilation.partner h T.S.U).kraus ((F A).2,(H u).2) ((F C).2,x.2) b.2
    simp only [Dilation.partner,SubsetCapacity.pairChannel,TensorFlags.flagged_kraus]
    erw [TensorFlags.flagged_kraus]
    let z := fun i => Dilation.word (p:=p) (ι:=Fin i) (h:=Nat.sqrt p)
    let X := (R.S.U (z _ (F A).1 (H u).1)).val x.1 b.1
    let Y := (T.S.U (z _ (F A).2 (H u).2)).val x.2 b.2
    refine Eq.trans ?_ (split_entry (m:=R.width) (n:=T.width) A C eq pos (conj X) (conj Y))
    rw [← map_mul]
    rfl

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Relabel -/
section
/-! Matching the Kraus operators of a full list, including the empty list.
The argument uses the basis relabelings of DeterministicChannelsPartition. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue ActualConsequences Operational RegularizedHolevo
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def compose {A B C : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel B C) :
    Relabel A C :=
  ⟨e.i.trans f.i,e.o.trans f.o,e.k.trans f.k,
    fun u a b => (e.entries u a b).trans (f.entries _ _ _)⟩

def parallel {A B C D : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel C D) :
    Relabel (tensorChannel A C) (tensorChannel B D) :=
  ⟨e.i.prodCongr f.i,e.o.prodCongr f.o,e.k.prodCongr f.k,
    fun u a b => congrArg₂ (· * ·) (e.entries u.1 a.1 b.1) (f.entries u.2 a.2 b.2)⟩

def repeatRelabel {T S : FiniteQuantumChannel} (e : Relabel T S) :
    (n : ℕ) → Relabel (blockChannel T n) (blockChannel S n)
  | 0 => e
  | n+1 => parallel (repeatRelabel e n) e

theorem rate_eq {T S : FiniteQuantumChannel} (e : Relabel T S) :
    T.regularizedHolevo = S.regularizedHolevo := by
  have eq (n : ℕ) : normalizedPowerHolevo T.channel n = normalizedPowerHolevo S.channel n :=
    congrArg (fun z : ℝ => z/((n+1:ℕ):ℝ)) (repeatRelabel e n).chi_eq
  unfold FiniteQuantumChannel.regularizedHolevo
  rw [funext eq]

def prefixRelabel (A : FiniteQuantumChannel) {B C : FiniteQuantumChannel} (e : Relabel B C) :
    Relabel (tensorChannel A B) (tensorChannel A C) :=
  parallel (show Relabel A A from ⟨.refl _,.refl _,.refl _,fun _ _ _ => rfl⟩) e

variable (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)

def initialMask (p : ℕ) [Fact p.Prime] :
    Relabel (bernoulli (vacuum p) l lo hi) (channelProduct []) where
  i := Equiv.refl _
  o := Equiv.uniqueProd Unit (Fin 0 → Bool)
  k := Equiv.ofUnique (Fin 0 → Bool × ZMod p) Unit
  entries u a b := by
    change (Flagged.maskChannel l lo hi (vacuum p).S.U).kraus u (a.1,a.2) b = 1
    have eq : Prod.fst ∘ u = a.1 := Subsingleton.elim (α:=Fin 0 → Bool) _ _
    simp only [Flagged.maskChannel,Flagged.independentChannel]
    erw [TensorFlags.flagged_kraus]
    simp only [eq,if_true]
    have hp : (∏ i : Fin 0, (if (u i).1 then l else 1-l) / (p : ℝ)) = 1 := by simp
    erw [hp]
    simp [vacuum,Subsingleton.elim (α:=Unit) a.2 b]
    exact Matrix.one_apply_eq (n:=Unit) (α:=ℂ) (b : Unit)

def initialPartner (p : ℕ) [Fact p.Prime] :
    Relabel (partner (vacuum p)) (channelProduct []) where
  i := Equiv.refl _
  o := Equiv.uniqueProd Unit (Fin 0 → (ZMod p)ˣ)
  k := (Equiv.uniqueProd (Fin 0 → Fin (Nat.sqrt p)) (Fin 0 → (ZMod p)ˣ)).trans
    (Equiv.ofUnique _ Unit)
  entries u a b := by
    let hh := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    change (Dilation.partner hh (vacuum p).S.U).kraus (u.1,u.2) (a.1,a.2) b = 1
    have eq : u.1 = a.1 := Subsingleton.elim (α:=Fin 0 → (ZMod p)ˣ) _ _
    simp only [Dilation.partner,SubsetCapacity.pairChannel]
    erw [TensorFlags.flagged_kraus]
    simp only [eq,if_true]
    simp [SubsetCapacity.prob,vacuum,BellOutput.conjugateUnitary,Subsingleton.elim (α:=Unit) a.2 b]
    change ((Real.sqrt (Fintype.card ((Fin 0 → (ZMod p)ˣ) × (Fin 0 → Fin p.sqrt)) : ℝ) : ℂ)⁻¹ *
      (1:Matrix Unit Unit ℂ) b b) = 1
    simp [Fintype.card_prod]
    exact Matrix.one_apply_eq (n:=Unit) (α:=ℂ) (b : Unit)

def catalogueMask : (xs : List (WeylBlock p)) →
    Relabel (bernoulli (assemble two xs) l lo hi) (maskProduct xs two l lo hi)
  | [] => initialMask l lo hi p
  | a :: xs => compose (splitMask (single a two) (assemble two xs) l lo hi)
      (prefixRelabel _ (catalogueMask xs))

def cataloguePartner : (xs : List (WeylBlock p)) →
    Relabel (partner (assemble two xs)) (dilationProduct xs two)
  | [] => initialPartner p
  | a :: xs => compose (splitPartner (single a two) (assemble two xs))
      (prefixRelabel _ (cataloguePartner xs))

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Estimates -/
section
/-! The separate costs of the two ordered projections. The second cost
is bounded below by a scalar estimate suitable for integer rounding. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Entropy Channels ActualConsequences DeterministicCatalogue Masks
variable {p H : ℕ} [Fact p.Prime] (R : Register p) (q : QualitativeParameters.Bounds p)

def Rates : Prop :=
  let l := retention q
  (bernoulli R q.l l.1 l.2).regularizedHolevo * Real.log 2 ≤
    R.width * (q.l*q.theta - Masks.ceiling q - Real.log 2*sharpShortfall p + Real.log 2/p) ∧
  (partner R).regularizedHolevo * Real.log 2 ≤ R.width * (Masks.ceiling q + Real.log 2/p)

theorem rates (two : (2:ZMod p) ≠ 0) (big : 336 ≤ Real.log (p:ℝ))
    (size : sharpThresholdSize p ≤ 2*H) (wide : 64*p*Real.log p ≤ Real.sqrt (2*halfWidth p H:ℕ)) :
    Rates (assemble two (orderedBlocks p H)) q := by
  unfold Rates
  intro l
  rw [rate_eq (catalogueMask two q.l l.1 l.2 _),rate_eq (cataloguePartner two _),ordered_width]
  exact ⟨mask_capacity two q big size wide,partner_capacity two q big size wide⟩

set_option maxHeartbeats 1000000 in
theorem estimates (big : 336 ≤ Real.log (p:ℝ)) (h : Rates R q) (even : Even R.width)
    (size : 2*p ≤ R.width) (wide : 64*p*Real.log p ≤ Real.sqrt R.width) :
    let m := R.width
    let a := cost (projection (first R))
    let b := cost (projection (second R))
    let joint := Scalar.log2 (Offset.jointRank p m)
    64*m*Real.log p/p + (m:ℝ)/p ≤ a + Offset.estimate q m - joint ∧
      Offset.estimate q m - (m:ℝ)/p ≤ b := by
  intro m a b joint
  let w := Offset.weight p m
  let P := first R
  let Q := second R
  have round : (m:ℝ)*q.l ≤ w ∧ |(w:ℝ)-m*q.l| ≤ 1 := by
    rw [show w = _ from Offset.weight_eq q m]
    exact (protected_size m q).2
  have hh := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have hS := rank_entropy hh (weight_le p m) R.S.U (card_sq R)
  have he : Offset.estimate q m * Real.log 2 =
      (Q.output (maximallyMixed _)).vonNeumann - m*Masks.ceiling q := by
    have d : Fintype.card R.D = Fintype.card (Fin (p^(m/2))) := by
      rw [Fintype.card_fin]
      apply card_dim R
      have : Even m := even
      exact (Nat.mul_div_cancel' this.two_dvd).symm
    unfold Offset.estimate Q second
    rw [div_mul_cancel₀ _ Scalar.log_two_pos.ne',partner_mixed,d]
  have hθ : Real.log ((p:ℝ)/Nat.sqrt p) = q.theta := by rw [q.theta_eq,q.root_eq]
  have positive : 0 ≤ q.theta := by
    have r := q.rate
    rw [q.L_eq] at r
    linarith only [r,big]
  have e : Offset.jointRank p m = rankBound p m (Nat.sqrt p) w := by
    rw [show w = _ from Offset.weight_eq q m]
    exact Offset.jointRank_eq q m
  change (P.output _).vonNeumann + (Q.output _).vonNeumann -
    Real.log (rankBound p m (Nat.sqrt p) w) = w * _ at hS
  rw [hθ,← e] at hS
  have t := mask_transfer R.S R.orth (retention q) (weight_le p m) round.2
  have u := t.trans (add_le_add h.1 le_rfl)
  have hb := mask_charge big size wide
  constructor
  · refine le_trans ?_ (sub_le_sub (add_le_add (cost_lower P) le_rfl) le_rfl)
    apply (mul_le_mul_iff_left₀ Scalar.log_two_pos).mp
    unfold joint Scalar.log2
    rw [sub_mul,add_mul,add_mul,sub_mul,div_mul_cancel₀ _ Scalar.log_two_pos.ne',he,
      div_mul_cancel₀ _ Scalar.log_two_pos.ne']
    have hz := mul_le_mul_of_nonneg_right round.1 positive
    change (FiniteQuantumChannel.ofKraus P).regularizedHolevo * Real.log 2 ≤ _ at u
    dsimp only [m] at hz hS u he ⊢
    simp only [div_eq_mul_inv] at hb u ⊢
    linarith only [hz,hS,hb,u]
  · refine le_trans ?_ (cost_lower Q)
    apply (mul_le_mul_iff_left₀ Scalar.log_two_pos).mp
    rw [sub_mul,he,sub_mul,div_mul_cancel₀ _ Scalar.log_two_pos.ne']
    have lo := h.2
    change (FiniteQuantumChannel.ofKraus Q).regularizedHolevo * Real.log 2 ≤ _ at lo
    unfold m
    simp only [div_eq_mul_inv] at lo ⊢
    linarith only [lo]

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Preparation -/
section
/-! The one-shot inequalities and the two margins for integer padding
for a register with the required individual rates. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Entropy Channels ActualConsequences DeterministicCatalogue Masks
variable {p : ℕ} [Fact p.Prime] (R : Register p) (q : QualitativeParameters.Bounds p)

set_option maxHeartbeats 1200000 in
theorem margins (big : 336 ≤ Real.log (p:ℝ)) (h : Rates R q) (even : Even R.width)
    (size : 2*p ≤ R.width) (wide : 64*p*Real.log p ≤ Real.sqrt R.width) :
    let m := R.width
    let ρ := stateOf (first R)
    let σ := stateOf (second R)
    let τ := joint ρ.state σ.state
    (oneShot τ:ℝ) ≤ cost ρ.state + cost σ.state - m/(2*p:ℝ) ∧
      2*(m/(4*p:ℝ)) ≤ 2*cost ρ.state - formation τ - (Offset.pairs p m:ℝ) ∧
      2*(m/(4*p:ℝ)) ≤ 2*cost σ.state - formation τ + (Offset.pairs p m:ℝ) := by
  intro m ρ σ τ
  have hw := weight_le p m
  have hh := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have er : Offset.jointRank p m = rankBound p m (Nat.sqrt p) (Offset.weight p m) := by
    rw [Offset.weight_eq q m]
    exact Offset.jointRank_eq q m
  have pos : 0 < Offset.jointRank p m := er.symm ▸ bound_pos hh hw
  obtain ⟨V,hV⟩ := columns R _ hw
  rw [← er] at hV
  have up : formation τ ≤ Scalar.log2 (Offset.jointRank p m) ∧
      oneShot τ ≤ Nat.clog 2 (Offset.jointRank p m) :=
    joint_upper (first R) (second R) V _ hV
  have cal : 64*m*Real.log p/p + (m:ℝ)/p ≤ cost ρ.state + Offset.estimate q m -
        Scalar.log2 (Offset.jointRank p m) ∧
      Offset.estimate q m - (m:ℝ)/p ≤ cost σ.state := estimates R q big h even size wide
  constructor
  · exact (Nat.cast_le.mpr up.2).trans (rounded_gap big size pos (by linarith only [cal.1,cal.2]))
  · exact Offset.gains q big even size pos up.1
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)/p)).trans cal.1) cal.2

end EntanglementCost.Catalogue
end
end

open EntanglementCost Nonadditivity Entropy Channels DeterministicCatalogue Masks
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem solution (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ∃ K H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      let pair := Catalogue.projections (odd_characteristic big) H
      let ρ := pair.1
      let σ := pair.2
      let τ := joint ρ.state σ.state
      IsFlat ρ.state (p^H) ∧ IsFlat σ.state (p^H) ∧
      ρ.dim * σ.dim = ((2*p*(p-1))^2 * Nat.sqrt p)^(2*H) ∧
      cost τ ≤ formation τ ∧ formation τ ≤ (oneShot τ:ℝ) ∧
      (oneShot τ:ℝ) ≤ cost ρ.state + cost σ.state - (2*(H:ℝ))/(2*p) ∧
      ∃ ω : BitState, BellPadding ρ σ (Offset.pairs p (2*H)) ω ∧
        ω.dim ≤ 2^(K*H) ∧
        (2*(H:ℝ))/(4*p) ≤ min (cost ω.left) (cost ω.right) - cost ω.input := by
  let base := (2*p*(p-1))^2 * Nat.sqrt p
  let k := Nat.clog 2 base
  obtain ⟨H₀,eligible⟩ := Catalogue.eventually_wide big
  refine ⟨10*k+1,H₀+1,?_⟩
  intro H hH pair ρ σ τ
  let q := Classical.choice (QualitativeParameters.wide_bounds p big)
  let two := odd_characteristic big
  let R := Catalogue.assemble two (orderedBlocks p H)
  have width : R.width = 2*H := Catalogue.ordered_width two H
  obtain ⟨size,mp,large,wide⟩ := eligible H (by omega)
  have rate : Catalogue.Rates R q := Catalogue.rates q two big size large
  have card := Catalogue.card_dim R H width
  have dim : ρ.dim * σ.dim = base^(2*H) := by
    have eq := dimensions (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
      (Catalogue.weight_le p R.width) R.S.U (Catalogue.card_sq R)
    exact eq.trans (congrArg (fun n => base^n) width)
  have bound : ρ.dim * σ.dim ≤ 2^(k*(2*H)) := by
    rw [dim,pow_mul 2 k]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) base) _
  have mar := Catalogue.margins R q big rate (width.symm ▸ even_two_mul H) (mp.trans_eq width.symm)
    (by rw [width]; exact wide)
  change (oneShot τ:ℝ) ≤ cost ρ.state + cost σ.state - R.width/(2*p:ℝ) ∧
    2*(R.width/(4*p:ℝ)) ≤ 2*cost ρ.state - formation τ - (Offset.pairs p R.width:ℝ) ∧
    2*(R.width/(4*p:ℝ)) ≤ 2*cost σ.state - formation τ + (Offset.pairs p R.width:ℝ) at mar
  rw [width,Nat.cast_mul,Nat.cast_ofNat] at mar
  refine ⟨card ▸ stateOf_flat (Catalogue.first R),card ▸ stateOf_flat (Catalogue.second R),
    dim,cost_le_formation τ,formation_le_oneShot τ,mar.1,?_⟩
  obtain ⟨ω,hpad,hsize,hgain⟩ := bell_branches ρ σ (Offset.pairs p (2*H)) _ bound
    ((2*(H:ℝ))/(4*p)) (by positivity) mar.2.1 mar.2.2
  refine ⟨ω,hpad,hsize.trans (Nat.pow_le_pow_right (by decide) ?_),hgain⟩
  rw [show (10*k+1)*H = 5*(k*(2*H))+H by ring]
  omega
