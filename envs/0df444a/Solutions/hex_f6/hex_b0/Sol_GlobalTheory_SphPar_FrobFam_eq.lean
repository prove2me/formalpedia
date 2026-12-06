-- Prove2me | solution 1 for GlobalTheory.SphPar.FrobFam.eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:06:23.587039+00:00
-- url     : https://prove2.me/submissions/c64cae02-aed2-4537-b5ae-215699792c96

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupportStatement
import Definitions.hex_9f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRankStatement
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabelStatement
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiserStatement
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
import Definitions.hex_55.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetRowOfGaloisRow
import Theorems.hex_a3.hex_fa.Thm_GlobalTheory_SphPar_ParGL_eq
import Theorems.hex_d7.hex_7d.Thm_GlobalTheory_SphPar_ParU_eq
import Theorems.hex_54.hex_af.Thm_GlobalTheory_SphPar_dense_frob
import Theorems.hex_5f.hex_1e.Thm_GlobalTheory_SphPar_eq_of_esymm
import Theorems.hex_8f.hex_dc.Thm_GlobalTheory_SphPar_exists_prime_notMem
import Theorems.hex_c4.hex_ab.Thm_GlobalTheory_SphPar_finite_over
import Theorems.hex_96.hex_98.Thm_GlobalTheory_SphPar_frobPoly_inj
import Theorems.hex_da.hex_b9.Thm_GlobalTheory_SphPar_normV_ne
import Theorems.hex_5d.hex_97.Thm_GlobalTheory_T_spherical_coefficient_elementary_symm
import Theorems.hex_3f.hex_fe.Thm_GlobalTheory_T_unramified_conjugate_place_uniformiser
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
namespace GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem IsPar.eq {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {n : ℕ} {lab : List ℤ → Prop} {c c' : List ℤ → ℂ}
    {s : Multiset ℂ} (h : IsPar P n lab c s) (h' : IsPar P n lab c' s) {d : List ℤ} (hd : lab d) : c d = c' d := by
  by_cases hP : Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal = P.asIdeal
  · obtain ⟨σ, ϖ, q, h1, h2⟩ := GlobalTheory.T.unramified_conjugate_place_uniformiser P hP
    exact (h.2 hP σ ϖ q h1 h2).eq h2 (h'.2 hP σ ϖ q h1 h2) hd
  · exact (h.1 hP).eq (h'.1 hP) hd
end GlobalTheory.SphPar
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.ConjugateSelfDual
variable {D : D7}
variable {V : HSp D} {J : Set (GA D V)} {χ : GA D V → ℂ} {S : Finset (HeightOneSpectrum (𝓞 D.host.F))}
  {lab : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → Prop} {c c' : Sys D}
theorem solution (hC : GlobalTheory.TwSys.Cheb) {n : ℕ} (h : FrobFam n S lab c) (h' : FrobFam n S lab c')
    {X : Set (HeightOneSpectrum (𝓞 D.host.E))} (hX : X.Finite)
    (he : ∀ P, P ∉ X → Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal ≠ P.asIdeal → OffS D S P ∧ ∀ k, k ≤ n →
      lab P (dualLab (splitLab n k)) ∧ c P (dualLab (splitLab n k)) = c' P (dualLab (splitLab n k)))
    {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : OffS D S P) {d : List ℤ} (hd : lab P d) : c P d = c' P d := by
  obtain ⟨l, hl, hlP⟩ := exists_prime_notMem P
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex l
  obtain ⟨f, hf, h⟩ := h l ι
  obtain ⟨f', hf', h'⟩ := h' l ι
  have key : ∀ g, (f g).charpoly = (f' g).charpoly := fun g => by
    refine Polynomial.funext fun x => ?_
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    refine congrFun (Continuous.ext_on (dense_frob hC (hX.union (finite_over hl.ne_zero)))
      (f := fun g => (Matrix.scalar (Fin n) x - f g).det) (g := fun g => (Matrix.scalar (Fin n) x - f' g).det)
      (continuous_const.sub hf).matrix_det (continuous_const.sub hf').matrix_det ?_) g
    rintro g ⟨Q, hQ, hs, B, hB, hg⟩
    rw [Set.mem_union, not_or] at hQ
    obtain ⟨ho, hk⟩ := he Q hQ.1 hs
    obtain ⟨s, h1, h2⟩ := h Q ho hQ.2
    obtain ⟨s', h1', h2'⟩ := h' Q ho hQ.2
    have e : s = s' := eq_of_esymm (h1.1 hs).1 (h1'.1 hs).1 fun k hkn => by
      have a := GlobalTheory.T.spherical_coefficient_elementary_symm _ Q n _ _ s k (h1.1 hs) hkn (hk k hkn).1
      have b := GlobalTheory.T.spherical_coefficient_elementary_symm _ Q n _ _ s' k (h1'.1 hs) hkn (hk k hkn).1
      rw [(hk k hkn).2, b] at a
      refine (mul_left_cancel₀ (fun e0 => ?_) a).symm
      exact normV_ne Q (Nat.cast_eq_zero.1 ((Complex.cpow_eq_zero_iff _ _).1 e0).1)
    have e2 : (f g).charpoly = (f' g).charpoly :=
      Polynomial.map_injective (ι : Qbar l →+* ℂ) ι.injective ((h2 B g hB hg).trans (e ▸ (h2' B g hB hg).symm))
    show (Matrix.scalar (Fin n) x - f g).det = (Matrix.scalar (Fin n) x - f' g).det
    rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly, e2]
  obtain ⟨s, h1, h2⟩ := h P hP hlP
  obtain ⟨s', h1', h2'⟩ := h' P hP hlP
  obtain ⟨B, hB⟩ := ReciprocityTheory.Gal.exists_isPlaceOver (AlgebraicClosure D.host.E) P
  obtain ⟨g, hg⟩ := ReciprocityTheory.Gal.exists_isFrob hB
  have e : s = s' := frobPoly_inj (normV_ne P) (by rw [← h2 B g hB hg, ← h2' B g hB hg, key])
  subst e
  exact h1.eq h1' hd
