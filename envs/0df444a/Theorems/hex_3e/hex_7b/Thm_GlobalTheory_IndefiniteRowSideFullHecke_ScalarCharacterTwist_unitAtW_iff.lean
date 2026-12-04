-- Prove2me | Theorems.hex_3e.hex_7b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScalarCharacterTwist_unitAtW_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.unitAtW_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:23.845808+00:00
-- url     : https://prove2.me/theorems/3e7b4533-fd30-5524-9af1-74ba98710533
-- title:
--   Scalar Character Twist: unit At W iff
-- statement:
--   The Scalar Character Twist construction uses the unit At W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L45-L60

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.unitAtW_iff (w : HeightOneSpectrum (𝓞 K)) (k : K) : UnitAtW σ w (σ k) ↔ w.valuation K k = 1 := by sorry
