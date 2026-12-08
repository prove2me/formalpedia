-- Prove2me | Theorems.hex_12.hex_6b.Thm_GlobalTheory_LevelSeriesScal_val_mul_sqrt_unit
-- name    : GlobalTheory.LevelSeriesScal.val_mul_sqrt_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:08:27.31718+00:00
-- url     : https://prove2.me/theorems/126bec8f-320f-5554-a4f6-25e76983288f
-- title:
--   Level Series Scal: val mul sqrt unit
-- statement:
--   The Level Series Scal construction uses the val mul sqrt unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitSupportedClassScalarMemValuationRing.lean#L144-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitSupportedClassScalarMemValuationRing.lean#L144-L254

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtPowOdd
import Definitions.hex_39.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValMulSqrtUnit
import Definitions.hex_0e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumerator
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_0a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnitsStatement
import Definitions.hex_84.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationEmbeddingGeneratorEqOneStatement
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationSqrtAbsNormEqOneStatement
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharOnIdMulSqrtAbsNormInvMemSubringStatement
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElemStdLatticeSandwichSplitSupportStatement
import Definitions.hex_78.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSupportedClassScalarMemValuationRing
import Theorems.hex_7c.hex_98.Thm_GlobalTheory_UnitOverP_val_mul_sqrt_unit
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
open GlobalTheory GlobalTheory.LevelSeriesScal
open GlobalTheory.UnitOverP Formalism.L2.Host

theorem GlobalTheory.LevelSeriesScal.val_mul_sqrt_unit (D : D7) (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E) (hχ : ChrEq c χ)
    (ex : D.what₂.Tau → ℚ) (hex : ∀ τ, HasInfExp D c τ (ex τ)) (p : ℕ) (A : ValuationSubring ℂ) (hp : p.Prime)
    (hpA : (p : ℂ) ∈ A.nonunits) (P : HeightOneSpectrum (𝓞 D.host.E)) (hpP : ((p : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) :
    ((χ.val P : ℂˣ) : ℂ) * ((Real.sqrt (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ∈ A ∧
      (((χ.val P : ℂˣ) : ℂ) * ((Real.sqrt (Ideal.absNorm P.asIdeal) : ℝ) : ℂ))⁻¹ ∈ A := by sorry
