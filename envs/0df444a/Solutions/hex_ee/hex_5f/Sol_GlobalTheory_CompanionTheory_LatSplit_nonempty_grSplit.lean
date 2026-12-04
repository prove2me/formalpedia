-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatSplit.nonempty_grSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:28.372623+00:00
-- url     : https://prove2.me/submissions/96a32f5d-2724-4b1c-9762-423809e8055f

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Theorems.hex_da.hex_33.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_section
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
namespace GlobalTheory.CompanionTheory.LatSplit
theorem _root_.solution : ∀ {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {I : Ideal A}
    (γ : DividedPowers I) (l m : ℕ), (∀ a : O, a ≠ 0 → ∃ k : ℕ, a ∣ (l : O) ^ k) → LatBase γ l m → Nonempty (GrSplit O γ m) := by
  intro O A _ _ _ _ _ I γ l m hdiv h
  have hc : (l : O) ≠ 0 := by
    intro h0
    have hl : (l : A) = 0 := by rw [← map_natCast (algebraMap O A), h0, map_zero]
    have h1 : (1 : A) ∈ pdP γ m := h.tf.tf m 1 (by rw [hl, zero_mul]; exact Ideal.zero_mem _)
    rw [h.tf.nil] at h1
    have h2 : (1 : A) = 0 := h1
    exact h.prime.ne_top (by rw [Ideal.eq_top_iff_one, h2]; exact I.zero_mem)
  have hsm : ∀ (k : ℕ) (x : A), ((l : O) ^ k) • x = (l : A) ^ k * x := by
    intro k x
    rw [Algebra.smul_def, map_pow, map_natCast]
  have htf : ∀ (r k : ℕ) (x : A), (l : A) ^ k * x ∈ pdP γ r → x ∈ pdP γ r := by
    intro r k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      exact h.tf.tf r x (ih _ (by rw [← mul_assoc, ← pow_succ]; exact hx))
  let L : ℕ → Submodule O A := fun r => (pdP γ r).restrictScalars O
  have hv : ∀ (r k : ℕ) (z : L r), (((l : O) ^ k • z : L r) : A) = (l : A) ^ k * z := fun r k z => hsm k z
  have hI : ∀ (n : ℕ) (x : A), x ∈ (Ideal.span {(l : A)} ^ n • ⊤ : Submodule A A) ↔ ∃ t, x = (l : A) ^ n * t := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, mul_comm _ _⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, mul_comm _ _⟩
  have ht : ∀ (r : ℕ) (a : O) (x : A), a ≠ 0 → a • x ∈ L r → x ∈ L r := by
    intro r a x ha hx
    obtain ⟨k, b, hb⟩ := hdiv a ha
    refine htf r k x ?_
    rw [← hsm, hb, mul_comm, mul_smul]
    exact (L r).smul_mem _ hx
  have hsec : ∀ r, ∃ s : (A ⧸ L r) →ₗ[O] A, ∀ n, (L r).mkQ (s n) = n := by
    intro r
    refine exists_section (L r) (l : O) hc (ht r) ?_ ?_
    · intro y hy
      refine Subtype.ext (h.cpl.toIsHausdorff.haus _ fun n => ?_)
      obtain ⟨z, hz⟩ := hy n
      rw [SModEq.zero, hI]
      exact ⟨z, by rw [← hv, ← hz]⟩
    · intro y hy
      have hz' : ∀ b, ∃ z : L r, (y (b + 1) : A) - y b = (l : A) ^ b * z := fun b => by
        obtain ⟨z, hz⟩ := hy b
        exact ⟨z, by rw [← hv]; exact congrArg Subtype.val hz⟩
      have hcau : ∀ {a b : ℕ}, a ≤ b → (y a : A) ≡ y b [SMOD (Ideal.span {(l : A)} ^ a • ⊤ : Submodule A A)] := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => rfl
        | succ b hab ih =>
          refine ih.trans ?_
          rw [SModEq.sub_mem, hI]
          obtain ⟨z, hz⟩ := hz' b
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          refine ⟨-((l : A) ^ d * z), ?_⟩
          rw [← neg_sub, hz, pow_add]
          ring
      obtain ⟨Lim, hLim⟩ := h.cpl.toIsPrecomplete.prec hcau
      have hl : ∀ n, ∃ t, Lim - y n = (l : A) ^ n * t := fun n => by
        obtain ⟨t, ht'⟩ := (hI _ _).1 ((SModEq.sub_mem).1 (hLim n))
        exact ⟨-t, by rw [← neg_sub, ht']; ring⟩
      have hLm : Lim ∈ pdP γ r := h.closed r Lim fun n => by
        obtain ⟨t, ht'⟩ := hl n
        refine Submodule.mem_sup.2 ⟨(l : A) ^ n * t, Ideal.mem_span_singleton.2 (Dvd.intro _ rfl), y n, (y n).2, ?_⟩
        rw [← ht']
        abel
      refine ⟨⟨Lim, hLm⟩, fun k => ?_⟩
      obtain ⟨t, ht'⟩ := hl k
      have htm : t ∈ pdP γ r := htf r k t (by rw [← ht']; exact (pdP γ r).sub_mem hLm (y k).2)
      exact ⟨⟨t, htm⟩, Subtype.ext (by rw [hv]; exact ht')⟩
  choose s hs using hsec
  have hmk : ∀ (r : ℕ) (x : A), (L r).mkQ x = 0 ↔ x ∈ L r := fun r x => Submodule.Quotient.mk_eq_zero _
  have hanti : ∀ r, pdP γ (r + 1) ≤ pdP γ r := fun r =>
    Ideal.span_mono fun z ⟨q, h1, h2, h3⟩ => ⟨q, h1, by omega, h3⟩
  have hflat : ∀ r, Module.Flat O ((L r).map (L (r + 1)).mkQ) := by
    intro r
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff _).1 hx
    obtain ⟨y, -, hy⟩ := x.2
    have h0 : a • (x : A ⧸ L (r + 1)) = 0 := congrArg Subtype.val hax
    rw [← hy, ← map_smul, hmk] at h0
    have h1 := ht _ a y (nonZeroDivisors.ne_zero ha) h0
    exact (Submodule.mem_bot _).2 (Subtype.ext (by rw [← hy]; exact (hmk _ _).2 h1))
  have hν : ∀ (r : ℕ) (n : (L r).map (L (r + 1)).mkQ), s (r + 1) n ∈ pdP γ r := by
    rintro r ⟨_, y, hy, rfl⟩
    have h1 : s (r + 1) ((L (r + 1)).mkQ y) - y ∈ pdP γ (r + 1) := (hmk _ _).1 (by rw [map_sub, hs, sub_self])
    have h2 := (pdP γ r).add_mem (hanti r h1) hy
    simpa using h2
  exact ⟨{ N := fun i => ↥((L i).map (L (i + 1)).mkQ)
           flat := fun i => hflat i
           ν := fun i => s (i + 1) ∘ₗ Submodule.subtype _
           mem := fun i n => hν i n
           inj := fun i n hn => Subtype.ext (by rw [← hs (i + 1) n]; exact (hmk _ _).2 hn)
           surj := fun i x hx => ⟨⟨(L (i + 1)).mkQ x, Submodule.mem_map_of_mem hx⟩,
             (hmk _ _).1 (by
               change (L (i + 1)).mkQ (x - s (i + 1) ((L (i + 1)).mkQ x)) = 0
               rw [map_sub, hs, sub_self])⟩
           nil := h.tf.nil }⟩
end GlobalTheory.CompanionTheory.LatSplit
