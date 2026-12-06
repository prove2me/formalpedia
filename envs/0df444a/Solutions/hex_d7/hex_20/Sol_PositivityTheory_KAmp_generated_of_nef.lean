-- Prove2me | solution 1 for PositivityTheory.KAmp.generated_of_nef
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:50.497118+00:00
-- url     : https://prove2.me/submissions/bb7202a7-9d7d-480f-af19-9a0bd2bfbed6

import Mathlib
import Definitions.hex_a0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanInputNefAmpleSectionCountStatement
import Definitions.hex_32.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanGenericPointSectionInputStatement
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_c7.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_A12
import Definitions.hex_1e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAmpleOfGenTwist
import Definitions.hex_fc.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistVanish
import Definitions.hex_4b.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenKoszulStep
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_42.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanScheme
import Definitions.hex_fd.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGeneratedCechTieX
import Definitions.hex_07.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNefF
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Definitions.hex_a7.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubalgebraOfInvMem
import Definitions.hex_08.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_SegreJoinGeneration_GeneratesOverSegreJoinTwist
import Theorems.hex_cf.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
import Theorems.hex_e5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
import Theorems.hex_a1.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_proof_3d75b7dc6f44
import Theorems.hex_bc.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
import Theorems.hex_f4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreTwist_proof_98c359fe71a6
import Theorems.hex_f0.hex_1c.Thm_PositivityTheory_KAmp_generatesOver_segreJoin_twist
import Theorems.hex_99.hex_f5.Thm_PositivityTheory_KAmp_kAt_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KAmp
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (IsNef IsGenerated KAt baseDeg)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization (segreJoin)
theorem solution (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (d : ℕ) (α : K → ℤ)
    (hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hrel : FieldNumbers.relDim (KH.mIdealOver F y) = ((d : ℕ) : WithBot (WithTop ℤ)))
    (hnef : IsNef F y α) (t : ℚ) (ht : 0 < t) :
    ∃ (a' : ℕ) (m : ℤ), 1 ≤ a' ∧ (m : ℚ) = a' * t ∧ IsGenerated F y (a' • α + fun _ => m) := by
  obtain ⟨a', m, ha', hm, hva⟩ := kAt_all d F (Unit ⊕ K) _ Ω (segreJoin y) (Sum.inl ())
    (Kleiman.SectionsOverLocalization.SegreBase.proof F K ι Ω y hnz).1
    ((Kleiman.SectionsOverLocalization.SegreDim.proof F K ι Ω y hnz).trans hrel) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg α)
    ((Kleiman.SectionsOverLocalization.SegreNef.proof Kleiman.SectionsOverLocalization.SegreDim.proof Kleiman.SectionsOverLocalization.SegreNum.proof
      F K ι Ω y hnz α).2 hnef) t ht
  obtain ⟨n, x', hx', hgen, -⟩ := hva
  have e : a' • IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) α + m • baseDeg (Sum.inl ()) =
      IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (a' • α) + m • baseDeg (Sum.inl ()) := by
    congr 1
    funext k
    cases k <;> simp [IndefiniteRowSideFullHecke.Kleiman2.pullDeg, Pi.mul_apply, Pi.natCast_apply]
  rw [e] at hx' hgen
  refine ⟨a', m, ha', hm, n, x', fun j => ?_, generatesOver_segreJoin_twist y (a' • α) m x' hgen⟩
  have := hx' j
  rwa [Kleiman.SectionsOverLocalization.SegreTwist.proof F K ι Ω y hnz] at this
