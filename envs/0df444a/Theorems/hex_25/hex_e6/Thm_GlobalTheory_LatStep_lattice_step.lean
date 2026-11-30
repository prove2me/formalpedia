-- Prove2me | Theorems.hex_25.hex_e6.Thm_GlobalTheory_LatStep_lattice_step
-- name    : GlobalTheory.LatStep.lattice_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:35.18441+00:00
-- url     : https://prove2.me/theorems/25e614f5-eee8-5de1-bc8e-43fd49b8baaa
-- title:
--   Lat Step: lattice step
-- statement:
--   The Lat Step construction uses the lattice step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralConjugatorsDifferByCentralizer.lean#L32-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralConjugatorsDifferByCentralizer.lean#L32-L89

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeBasisIntegrality
import Definitions.hex_d0.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealIntegralLattice
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisRingEventuallyStatement
import Definitions.hex_c7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOneTmulAdicIntegralCoordsStatement
import Definitions.hex_ee.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasisStatement
import Definitions.hex_63.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeftBasisCoordsAdicCompletionStatement
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostAllPlacesBasisIntegral
import Definitions.hex_f3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisChangeAdicTensorIdentity
import Definitions.hex_d7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOverSubfieldEmbedding
import Definitions.hex_e5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatumStatement
import Definitions.hex_6e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjOfIntegralConjGeneratorStatement
import Definitions.hex_8d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugatorsDifferByCentralizer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatStep

theorem GlobalTheory.LatStep.lattice_step : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (γ : G.Cˣ), (minpoly G.F (γ : G.C)).natDegree = G.n →
    (minpoly G.F (γ : G.C)).Separable → ∀ (L : Type) [Field L] [NumberField L] (ι : L →ₐ[ℚ] G.C),
    Function.Injective ι → (∀ z : G.C, z * γ = γ * z ↔ ∃ w, ι w = z) → ∀ (κ : Type) (b : Module.Basis κ ℚ G.C),
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ v ∉ S, ∀ X X' : (v.adicCompletion ℚ ⊗[ℚ] G.C)ˣ,
      IsIntB v b (↑X * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (γ : G.C)) * ↑X⁻¹) →
      IsIntB v b (↑X' * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] (γ : G.C)) * ↑X'⁻¹) →
      ∃ m : (v.adicCompletion ℚ ⊗[ℚ] L)ˣ,
        IsIntB v b (↑X * Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) ι ↑m * ↑X'⁻¹) ∧
        IsIntB v b (↑X' * Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) ι ↑m⁻¹ * ↑X⁻¹) := by sorry
