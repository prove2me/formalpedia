-- Prove2me | solution 1 for KStar.IdealValuations.exists_pow_of_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:21.290248+00:00
-- url     : https://prove2.me/submissions/2dbdfc29-248a-4d14-bf06-e77dd006dc3c

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
import Theorems.hex_28.hex_d8.Thm_KStar_IdealValuations_norm_aut_and_roots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
private theorem lr_mem (x : PadicAlgCl l) : x ∈ lrO l ↔ ‖x‖ ≤ 1 := by
  rw [lrO, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, PadicAlgCl.valuation_coe]
  rfl
private theorem lr_max (x : lrO l) :
    x ∈ IsLocalRing.maximalIdeal (lrO l) ↔ ‖(x : PadicAlgCl l)‖ < 1 := by
  unfold lrO at x ⊢
  rw [Valuation.mem_maximalIdeal_iff, ← NNReal.coe_lt_coe, PadicAlgCl.valuation_coe]
  rfl
private theorem lr_res (x y : lrO l) :
    IsLocalRing.residue (lrO l) x = IsLocalRing.residue (lrO l) y ↔
      ‖(x : PadicAlgCl l) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, lr_max]
  rfl
private theorem lr_char : CharP (IsLocalRing.ResidueField (lrO l)) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
  rw [← map_natCast (IsLocalRing.residue (lrO l)), IsLocalRing.residue_eq_zero_iff, lr_max]
  have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
  have h2 : ((l : lrO l) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by
    simp
  rw [h2]
  exact h.trans_lt Padic.norm_p_lt_one
private theorem lr_aut (g : Gal(PadicAlgCl l/ℚ_[l])) (x : PadicAlgCl l) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm
private theorem lr_norm_root {m : ℕ} {ζ : PadicAlgCl l} (hm : ¬ l ∣ m) (h : ζ ^ m = 1) :
    ‖ζ‖ = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).mp h1
private theorem lr_field_pow {k : Type*} [Field k] [CharP k l] (φ : k →+* k) {m : ℕ}
    (hm : ¬ l ∣ m) : ∃ j : ℕ, ∀ a : k, a ^ m = 1 → φ a = a ^ l ^ j := by
  have hl : l.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hf : m.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)).ne'
  let F : Subfield k := RingHom.eqLocusField (iterateFrobenius k l m.totient) (RingHom.id k)
  have hF : ∀ a, a ∈ F ↔ a ^ l ^ m.totient = a := fun a => Iff.rfl
  have : Finite F := by
    classical
    have hne := FiniteField.X_pow_card_pow_sub_X_ne_zero k hf hl.one_lt
    refine Set.Finite.subset (s := (((Polynomial.X ^ l ^ m.totient - Polynomial.X :
      Polynomial k).roots.toFinset : Finset k) : Set k)) (Finset.finite_toSet _) ?_
    intro a ha
    have ha' := (hF a).mp ha
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hne]
    simp [ha']
  let ψ : F →+* F := φ.restrict F F fun a ha => by
    rw [hF] at ha ⊢
    rw [← map_pow, ha]
  let : Algebra (ZMod l) F := ZMod.algebra _ _
  let ψ' : F →ₐ[ZMod l] F :=
    { ψ with commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod (ψ.comp (algebraMap _ _))
        (algebraMap (ZMod l) F)) r }
  let e : F ≃ₐ[ZMod l] F :=
    AlgEquiv.ofBijective ψ' (Finite.injective_iff_bijective.mp ψ.injective)
  obtain ⟨j, hj⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod l) l F e
  refine ⟨j, fun a ha => ?_⟩
  have haF : a ∈ F := by
    rw [hF]
    have h1 : l ^ m.totient ≡ 1 [MOD m] :=
      Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hl).mpr hm)
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hl.pos)).mp h1.symm
    have h2 : l ^ m.totient = m * c + 1 := by
      have := Nat.one_le_pow m.totient _ hl.pos
      omega
    rw [h2, pow_succ, pow_mul, ha, one_pow, one_mul]
  have h := congrArg Subtype.val (hj ⟨a, haF⟩)
  rw [Nat.card_zmod] at h
  exact h
end KStar.IdealValuations
end

set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
namespace KStar.IdealValuations
theorem _root_.solution (g : Gal(PadicAlgCl l/ℚ_[l])) {m : ℕ} (hm : ¬ l ∣ m) :
    ∃ j : ℕ, ∀ ζ : PadicAlgCl l, ζ ^ m = 1 → g ζ = ζ ^ l ^ j := by
  have := lr_char (l := l)
  let gO : lrO l →+* lrO l := (g : PadicAlgCl l →+* PadicAlgCl l).restrict (lrO l) (lrO l)
    fun x hx => (lr_mem _).mpr ((lr_aut g x).trans_le ((lr_mem _).mp hx))
  have : IsLocalHom gO := ⟨fun x hx => by
    rw [← IsLocalRing.notMem_maximalIdeal, lr_max] at hx ⊢
    rw [← lr_aut g]
    exact hx⟩
  obtain ⟨j, hj⟩ := lr_field_pow (IsLocalRing.ResidueField.map gO) hm
  refine ⟨j, fun ζ h => ?_⟩
  let a : lrO l := ⟨ζ, (lr_mem _).mpr (lr_norm_root hm h).le⟩
  have ha : a ^ m = 1 := Subtype.ext h
  have h1 := hj (IsLocalRing.residue _ a) (by rw [← map_pow, ha, map_one])
  rw [IsLocalRing.ResidueField.map_residue, ← map_pow, lr_res] at h1
  refine norm_aut_and_roots.2 m _ _ hm (by rw [← map_pow, h, map_one]) ?_ h1
  rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
end KStar.IdealValuations
