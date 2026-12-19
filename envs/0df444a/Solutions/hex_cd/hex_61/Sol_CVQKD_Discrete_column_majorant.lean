-- Prove2me | solution 1 for CVQKD.Discrete.column_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:31:46.902561+00:00
-- url     : https://prove2.me/submissions/0def5213-98a6-4040-bfd8-b334f9c3d094

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e1.hex_60.Thm_CVQKD_Discrete_bobAmplitude_density
import Theorems.hex_fa.hex_5b.Thm_CVQKD_Discrete_bobAmplitude_support
import Theorems.hex_5e.hex_3c.Thm_CVQKD_Discrete_complete_spectral
import Theorems.hex_4f.hex_cc.Thm_CVQKD_Discrete_joint_rows
import Theorems.hex_14.hex_d3.Thm_CVQKD_Discrete_unitColumn_overlap
import Theorems.hex_6b.hex_55.Thm_CVQKD_Discrete_unitColumn_spec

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ hn

theorem solution {B : Type*} (d : HilbertBasis B ℂ (Space (Fin n)))
    {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (p : I → ℝ) (v : I → CanonicalCopy n)
    (q : J → ℝ) (w : Outcome n → J → CanonicalCopy n)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hqg : ∀ y i j, inner ℂ (w y i) (w y j) = if i = j then (q i : ℂ) else 0)
    (ht : HasSum (fun i => rankOneHermitian (v i)) (eveMarginal n Λ))
    (hz : ∀ y, HasSum (fun j => rankOneHermitian (w y j)) (bobConditional n Λ y)) :
    filterCost hn hΛ hR d ≤ ∫⁻ y : Outcome n,
      ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ∑' i, ∑' j, ENNReal.ofReal (columnMoment R x p v q (w y) i j) := by
  let u := unitColumn p v
  obtain ⟨ho,he,ht'⟩ := unitColumn_spec p v _ hp hpg ht
  let a := fun i : {i // 0 < p i} => p i.val
  obtain ⟨L,b,k,hk,hb,hz'⟩ := complete_spectral a u ho ht'
  let _ : Countable L := CVQKD.Heterodyne.hilbertBasis_countable b
  have hb' (i) : (R • operator (eveMarginal n Λ)) (b (k i)) = ((R * a i:ℝ):ℂ) • b (k i) := by
    rw [smul_apply,hb,show u i = unitColumn p v i from rfl,he,← Complex.coe_smul,smul_smul,
      Complex.ofReal_mul]
  have hnul (r : L) (hr : r ∉ Set.range k) : (R • operator (eveMarginal n Λ)) (b r) = 0 := by
    rw [smul_apply,hz' r hr,smul_zero]
  unfold filterCost
  apply lintegral_mono_ae
  filter_upwards [bobAmplitude_support hΛ hn hR b] with y hy
  obtain ⟨_,he',ht''⟩ := unitColumn_spec q (w y) _ hq (hqg y) (hz y)
  apply mul_le_mul' le_rfl
  refine le_trans (joint_rows (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)
    d b k hk (fun i => R * a i) (fun i => mul_pos hR i.property) hb' hnul hy
    (bobAmplitude_density hΛ n y) (fun j : {j // 0 < q j} => q j.val)
    (fun j => j.property) (unitColumn q (w y)) he' ht'' hx hx') ?_
  simp only [hb,u,unitColumn_overlap,a]
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.coe_injective (p := fun i => 0 < p i)) _)
  exact ENNReal.tsum_comp_le_tsum_of_injective (Subtype.coe_injective (p := fun j => 0 < q j))
    (fun j => ENNReal.ofReal (columnMoment R x p v q (w y) i.val j))
