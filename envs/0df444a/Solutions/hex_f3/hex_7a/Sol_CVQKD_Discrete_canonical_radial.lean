-- Prove2me | solution 1 for CVQKD.Discrete.canonical_radial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:48.006414+00:00
-- url     : https://prove2.me/submissions/57dee083-6624-421b-9f47-efa352f3abb4

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_8e.hex_bf.Thm_CVQKD_Discrete_canonical_duplicates
import Theorems.hex_52.hex_15.Thm_CVQKD_Discrete_duplicate_coefficients

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1)
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re ≤ 1) :
    ∃ g : ArrayCoeff K q, RadialExpansion n η g (physicalEveEquiv n (canonicalVector n K ρ)) := by
  let ψ := canonicalVector n K ρ
  let v (i : Fin (K+1) × Fin q) := duplicate n i.2 i.1 ψ
  have hc := fun m : Fin q => canonical_duplicates (by omega) hρ m
  have hm : ∀ i, v i ∈ pairCutoff n (K+q-1) := fun i => (hc i.2).1 i.1
  choose g hi h2 hu he using fun i => duplicate_coefficients (q := q) hn h0 h1 herr (hm i)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨g,hi,h2,?_,?_⟩
  · have hh : ∑ i, ‖v i‖^2 ≤ (q:ℝ) := by
      rw [Fintype.sum_prod_type_right]
      exact (Finset.sum_le_sum (fun m _ => (hc m).2.1.trans ht)).trans_eq (by simp)
    rw [show (∫ Λ, radialEnergy g Λ ∂truncatedMeasure n η) = ∑ i,
          ∫ Λ, ‖g i Λ‖^2 ∂truncatedMeasure n η from integral_finsetSum _ (fun i _ => h2 i)]
    refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
    rw [← Finset.mul_sum,← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
      (sub_pos.mpr herr).le) (sq_nonneg ((q:ℝ)⁻¹))).trans_eq ?_
    field_simp
  · rw [copyPiece,Fintype.sum_prod_type_right]
    simp only [he,map_smul,v,← Finset.smul_sum]
    have hl := fun m : Fin q => (hc m).2.2
    unfold ψ
    simp_rw [hl]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]
