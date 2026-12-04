-- Prove2me | solution 1 for GlobalTheory.T.exists_fundamental_domain_GL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:25:34.932967+00:00
-- url     : https://prove2.me/submissions/066ea937-ef94-4157-b0d6-9ece0a3a90da

import Mathlib
import Definitions.hex_f8.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFundamentalDomainGL
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_e8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFundamentalDomainGLStatement
import Theorems.hex_db.hex_15.Thm_GlobalTheory_CompanionTheory_FinDisc_exists_isFundamentalDomain_of_isSqInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (GA E N)] [BorelSpace (GA E N)]
  (μ : Measure (GA E N)) [μ.IsHaarMeasure] (φ : GA E N → ℂ), IsSqInt φ →
  ∃ F : Set (GA E N), IsFundamentalDomain (latticeGL E N) F μ := by
  first | exact @GlobalTheory.CompanionTheory.FinDisc.exists_isFundamentalDomain_of_isSqInt | (intros; apply GlobalTheory.CompanionTheory.FinDisc.exists_isFundamentalDomain_of_isSqInt <;> all_goals assumption)
