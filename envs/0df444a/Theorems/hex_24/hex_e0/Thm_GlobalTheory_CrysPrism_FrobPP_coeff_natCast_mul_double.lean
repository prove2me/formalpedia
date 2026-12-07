-- Prove2me | Theorems.hex_24.hex_e0.Thm_GlobalTheory_CrysPrism_FrobPP_coeff_natCast_mul_double
-- name    : GlobalTheory.CrysPrism.FrobPP.coeff_natCast_mul_double
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:56.502007+00:00
-- url     : https://prove2.me/theorems/24e0e385-5758-5915-a2ce-6ae563144b33
-- title:
--   Frob PP: coeff nat Cast mul double
-- statement:
--   The Frob PP construction uses the coeff nat Cast mul double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemPPSetCongr.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemPPSetCongr.lean#L30-L32

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMemCrystallinePrismDividedPowerFamiliesStatement
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffFamilyFrobeniusCongrPowStatement
import Definitions.hex_37.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformizerFamilyFrobeniusCongrPowStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPowStatement
import Definitions.hex_69.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPowStatement
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerFamilySingleEqMulStatement
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBoxStatement
import Definitions.hex_c6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBoxStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeriesStatement
import Definitions.hex_75.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCongrOfFiniteOfLocalDividedPowerStatement
import Definitions.hex_f0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPreservesLadicDecayDividedPowerStatement
import Definitions.hex_69.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism
open GlobalTheory.CrysPrism.FrobPP
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O)

theorem GlobalTheory.CrysPrism.FrobPP.coeff_natCast_mul_double {R : Type} [CommRing R] (m : ℕ) (G : R⟦X⟧⟦X⟧) (i n : ℕ) :
    coeff n (coeff i ((m : R⟦X⟧⟦X⟧) * G)) = (m : R) * coeff n (coeff i G) := by sorry
