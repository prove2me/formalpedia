-- Prove2me | Theorems.hex_15.hex_d4.Thm_PositivityTheory_RgHe_A_Pf_conv_of
-- name    : PositivityTheory.RgHe.A.Pf.conv_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:24.739227+00:00
-- url     : https://prove2.me/theorems/15d4757d-1565-554d-9e34-0af7083add66
-- title:
--   Pf: conv of
-- statement:
--   The Pf construction uses the conv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/SchurFiniteDimensionality/IsFdOfSchurK.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/SchurFiniteDimensionality/IsFdOfSchurK.lean#L14-L39

import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Definitions.hex_c7.hex_9d.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Imports
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_f1.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SchurFiniteDimensionality_IsFdOfSchurK
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.A PositivityTheory.RgHe.A.Pf

theorem PositivityTheory.RgHe.A.Pf.conv_of {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ] (ν : Measure Γ) {A : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] (σ : Γ → (A →L[ℂ] A)) (d : ℝ) (hσ : IsU σ) (hd : IsFd ν σ d)
    (w : A) (hw : ‖w‖ = 1) (x : Γ) :
    ∫ g, star ⟪w, σ g w⟫_ℂ * star ⟪w, σ (g⁻¹ * x) w⟫_ℂ ∂ν = ((d⁻¹ : ℝ) : ℂ) * star ⟪w, σ x w⟫_ℂ := by sorry
