-- Prove2me | Theorems.hex_15.hex_2c.Thm_GlobalTheory_GLSlice_span_props
-- name    : GlobalTheory.GLSlice.span_props
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:39:37.379698+00:00
-- url     : https://prove2.me/theorems/152cbf08-da6f-532e-8aa8-6e18534917c5
-- title:
--   GLSlice: span props
-- statement:
--   The GLSlice construction uses the span props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L51-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L51-L84

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_d3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainUnipotent
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothing
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegralStatement
import Definitions.hex_63.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariantStatement
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowthStatement
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocksStatement
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPoStatement
import Definitions.hex_d3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevel
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.LeviGA GlobalTheory.AutGrowth Polynomial
open Formalism.REAL (qdet)
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ}

theorem GlobalTheory.GLSlice.span_props (L : Subgroup (GL (Fin a) (Af E))) (W : Submodule ℂ (Kinf E a → ℂ))
    {X : Set (Module.End ℂ (Sm E a) → ℂ)} (hX : X.Finite) (N : ℕ) :
    ∃ Q : (E →+* ℂ) → ℂ → ℂ[X], (∀ τ u, Q τ u ≠ 0) ∧ ∀ φ ∈ Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L W X N),
      (∀ γ g, φ.1 (ratGL E a γ * g) = φ.1 g) ∧ (∀ k ∈ L, finRep E a k φ = φ) ∧ φ.1 ∈ growth E a ∧
        ∀ τ u, aeval (qdet (Eop (a := a) τ) u) (Q τ u) φ = 0 := by sorry
