-- Prove2me | Theorems.hex_23.hex_d2.Thm_GlobalTheory_FiltrationJumpMultiplicity_finsum_multV_neg
-- name    : GlobalTheory.FiltrationJumpMultiplicity.finsum_multV_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:49:27.629952+00:00
-- url     : https://prove2.me/theorems/23d2bcf0-744d-5041-9bfe-d31187b422ae
-- title:
--   Filtration Jump Multiplicity: finsum mult V neg
-- statement:
--   The Filtration Jump Multiplicity construction uses the finsum mult V neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoDimensionSaturationUnramified.lean#L68-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoDimensionSaturationUnramified.lean#L68-L109

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionFormulaConcretePeriodRings
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_e9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedTrivialLocalStatement
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionSaturationUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.FiltrationJumpMultiplicity
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem GlobalTheory.FiltrationJumpMultiplicity.finsum_multV_neg (ρ : Representation LL G V) (τ : K →ₐ[Qp] LL)
    [FiniteDimensional LL ↥(DdRE PD ρ τ)] :
    ∑ᶠ (a : ℤ) (_ : a < 0), multV PD ρ τ a =
      (finrank LL ↥(DdRE PD ρ τ) : ℤ) - finrank LL ↥(FildR PD ρ τ 0) := by sorry
