-- Prove2me | Theorems.hex_3e.hex_94.Thm_GlobalTheory_TameType_inePol_of_unr
-- name    : GlobalTheory.TameType.inePol_of_unr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:56:03.286995+00:00
-- url     : https://prove2.me/theorems/3e94b88a-2b27-57d8-8879-9efc7e56909c
-- title:
--   Tame Type: ine Pol of unr
-- statement:
--   The Tame Type construction uses the ine Pol of unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterMonodromyZeroOfUnramified.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterMonodromyZeroOfUnramified.lean#L44-L47

import Mathlib
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_4e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterMonodromyZeroOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.TameType
open GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}

theorem GlobalTheory.TameType.inePol_of_unr {a : WD h} (ha : a.unr) {σ : G E Ω} (hσ : σ ∈ Ine (F := E) B) :
    a.inePol σ = (X - 1) ^ a.lpDim := by sorry
