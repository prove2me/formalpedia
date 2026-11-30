-- Prove2me | solution 1 for GlobalTheory.ZJ.FibreCoord.exists_local_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:15.973771+00:00
-- url     : https://prove2.me/submissions/b6df8f84-c142-4848-9cce-05f1fe48855c

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalCoordinates
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_53.hex_51.Thm_GlobalTheory_AugCot_nonempty_basis_of_locally
import Theorems.hex_72.hex_16.Thm_GlobalTheory_AugCot_smooth_of_locally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreCoord
namespace GlobalTheory.ZJ.FibreCoord
theorem _root_.solution {K B : Type} [Field K] [CommRing B] [Algebra K B] {g : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap K B)) (χ : B →ₐ[K] K) :
    ∃ (t : Fin g → B) (s : B), χ s ≠ 0 ∧ (∀ i, χ (t i) = 0) ∧
      ∀ b, χ b = 0 → s * b ∈ Ideal.span (Set.range t) := by
  haveI := AugCot.smooth_of_locally h
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨e⟩ := AugCot.nonempty_basis_of_locally χ h
  choose t ht using fun i => (RingHom.ker χ).toCotangent_surjective (e i)
  let m := RingHom.ker χ
  let J : Ideal B := Ideal.span (Set.range fun i => (t i : B))
  have hle : m ≤ J ⊔ m • m := by
    intro b hb
    have h1 : AugCot.d χ (b - ∑ i, e.repr (AugCot.d χ b) i • (t i : B)) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, AugCot.d_coe]
      have := e.sum_repr (AugCot.d χ b)
      rw [sub_eq_zero]
      conv_lhs => rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [← ht i]
    rw [AugCot.d_eq_zero_iff] at h1
    have h2 : χ (b - ∑ i, e.repr (AugCot.d χ b) i • (t i : B)) = 0 := by
      have hb' : χ b = 0 := hb
      have ht' : ∀ i, χ (t i) = 0 := fun i => (t i).2
      simp [map_sum, hb', ht']
    rw [h2, map_zero, sub_zero, pow_two] at h1
    have h3 : ∑ i, e.repr (AugCot.d χ b) i • (t i : B) ∈ J :=
      Ideal.sum_mem _ fun i _ => by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have := Ideal.add_mem _ (Ideal.mem_sup_left (T := m • m) h3) (Ideal.mem_sup_right (S := J) h1)
    simpa using this
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (Submodule.map (Submodule.mkQ J) m) (Submodule.FG.map _ (IsNoetherian.noetherian m)) (by
      rw [← Submodule.map_smul'', Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ]
      exact hle)
  refine ⟨fun i => t i, r, ?_, fun i => (t i).2, fun b hb => ?_⟩
  · have : χ (r - 1) = 0 := hr
    rw [map_sub, map_one, sub_eq_zero] at this
    simp [this]
  · have := hr' (Submodule.mkQ J b) (Submodule.mem_map_of_mem hb)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
end GlobalTheory.ZJ.FibreCoord
