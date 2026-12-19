-- Prove2me | solution 1 for CVQKD.Discrete.radial_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:50:23.349203+00:00
-- url     : https://prove2.me/submissions/8f632305-ef47-4eeb-b931-c007bf2849a3

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_7d.hex_12.Thm_CVQKD_Discrete_RadialExpansion_bad_union
import Theorems.hex_8c.hex_8c.Thm_CVQKD_Discrete_RadialExpansion_integral
import Theorems.hex_fc.hex_e7.Thm_CVQKD_Discrete_RadialExpansion_subtract
import Theorems.hex_f3.hex_7a.Thm_CVQKD_Discrete_canonical_radial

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
variable {K k q : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (hq : 0 < q) (herr : errorBound n (K+q-1) η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (htr : (TraceClass.trace ρ).re ≤ 1) (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    ∃ g : ArrayCoeff K q, RadialExpansion n η g (canonicalInput n K ρ) ∧
      (∫ Λ, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) = canonicalInput n K ρ ∧
      retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
        (canonicalInput n K ρ - copyPiece n η g Sᶜ) ≤
        (q * (Real.exp (-u) + Real.exp (-v))) * ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η := by
  let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  obtain ⟨g,hg⟩ := canonical_radial hn h0 h1 hq herr (inputMarginal_positive n K ρ hρ)
    (by rw [inputMarginal_trace n K ρ hk]; exact htr)
  refine ⟨g,hg,?_,?_⟩
  · rw [← setIntegral_univ, (hg.integral (by omega) h1 _).2, hg.full]
    rfl
  · rw [canonicalInput,hg.subtract (by omega) h1 hS]
    exact hg.bad_union hq hn h1 A B hAB hs ht ha hb L hA hB ρ hρ hk e₀ he₀ u v
