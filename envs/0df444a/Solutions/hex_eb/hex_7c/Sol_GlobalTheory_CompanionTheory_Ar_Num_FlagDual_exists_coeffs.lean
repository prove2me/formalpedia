-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagDual.exists_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:02.513135+00:00
-- url     : https://prove2.me/submissions/f9f0f23f-1dd6-4187-b708-57bfda7a05ff

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagDual
variable {O Ω : Type*} [CommRing O] [Field Ω] [Algebra O Ω]
variable {V V₁ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagDual
theorem _root_.solution (R : Subalgebra O Ω) (L : AddSubgroup V)
    (hst : ∀ a ∈ R, ∀ v ∈ L, a • v ∈ L) (w : Module.Basis (Fin N) Ω V) (m : Fin N → Ω)
    (hg : ∀ i s, (∃ v ∈ L, (∀ j, i < j → w.repr v j = 0) ∧ w.repr v i = s) ↔ ∃ a ∈ R, s = a * m i)
    (e : Fin N → V) (heL : ∀ i, e i ∈ L) (hez : ∀ i j, i < j → w.repr (e i) j = 0)
    (hed : ∀ i, w.repr (e i) i = m i) (k : ℕ) :
    ∀ v ∈ L, (∀ j : Fin N, k ≤ j.val → w.repr v j = 0) →
      ∃ c : Fin N → Ω, (∀ i, c i ∈ R) ∧ v = ∑ i, c i • e i := by
  induction k with
  | zero =>
    intro v _ hv
    refine ⟨0, fun _ => zero_mem _, ?_⟩
    have : v = 0 := by
      apply w.repr.injective
      ext j
      simpa using hv j (Nat.zero_le _)
    simp [this]
  | succ k ih =>
    intro v hvL hv
    by_cases hk : k < N
    · set i : Fin N := ⟨k, hk⟩ with hi
      obtain ⟨a, haR, ha⟩ := (hg i (w.repr v i)).1
        ⟨v, hvL, fun j hj => hv j (by
          have : i.val < j.val := hj
          simpa [hi] using this), rfl⟩
      have hv' : v - a • e i ∈ L := sub_mem hvL (hst a haR _ (heL i))
      obtain ⟨c, hcR, hc⟩ := ih _ hv' (fun j hj => by
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · have hij : i < j := by
            show i.val < j.val
            simpa [hi] using hlt
          have h1 : w.repr v j = 0 := hv j hlt
          simp [h1, hez i j hij]
        · have hij : j = i := Fin.ext (by simp [hi, heq])
          subst hij
          simp [hed, ha])
      refine ⟨fun l => c l + (if l = i then a else 0), fun l => ?_, ?_⟩
      · refine add_mem (hcR l) ?_
        split_ifs
        · exact haR
        · exact zero_mem _
      · have : v = (v - a • e i) + a • e i := by abel
        rw [this, hc]
        simp [add_smul, Finset.sum_add_distrib, ite_smul]
    · exact ih v hvL (fun j _ => hv j (by have := j.isLt; omega))
end GlobalTheory.CompanionTheory.Ar.Num.FlagDual
