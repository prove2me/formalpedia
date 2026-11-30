-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.jet_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:36.661598+00:00
-- url     : https://prove2.me/submissions/06e60901-d6bd-487c-a088-3a21e2cd5c9f

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution {k : Type} [Field k] {κ : Type} (m : ℕ) (q : Sp (Jet k κ m)) (s : Sp k) :
    (spMap ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k)) s = q := by
  have hs : Function.Surjective ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) := fun c =>
    ⟨algebraMap k _ c, (jetAug : Jet k κ m →ₐ[k] k).commutes c⟩
  have hm : (RingHom.ker ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hs
  have hq : (q : PrimeSpectrum (Jet k κ m)).asIdeal.IsPrime := (q : PrimeSpectrum (Jet k κ m)).isPrime
  have hle : RingHom.ker ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) ≤ (q : PrimeSpectrum (Jet k κ m)).asIdeal := by
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hc : MvPolynomial.constantCoeff P = 0 := by
      have : ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) (Ideal.Quotient.mk _ P) = MvPolynomial.constantCoeff P := by
        simp only [jetAug, liftJet]
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp_all
        | mul_X a i ha => simp_all
      rw [← this]; exact ha
    have hP : P ∈ orig k κ := by simpa [hc] using sub_const_mem_orig P
    refine hq.mem_of_pow_mem (m + 1) ?_
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hP _)]
    exact Ideal.zero_mem _
  have heq := hm.eq_of_le hq.ne_top hle
  have hb : ((s : PrimeSpectrum k).asIdeal) = ⊥ :=
    haveI : (s : PrimeSpectrum k).asIdeal.IsPrime := (s : PrimeSpectrum k).isPrime
    Ideal.eq_bot_of_prime _
  apply PrimeSpectrum.ext
  refine Eq.trans ?_ heq
  show Ideal.comap _ (s : PrimeSpectrum k).asIdeal = _
  rw [hb]
  rfl
end GlobalTheory.CompanionTheory.Ar.Coc
