-- Prove2me | Theorems.hex_2b.hex_29.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScalarCharacterTwist_hasVal_vp_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.hasVal_vp_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:06:13.365974+00:00
-- url     : https://prove2.me/theorems/2b29e81e-8909-5aa3-8aee-beac1819c189
-- title:
--   Scalar Character Twist: has Val vp iff
-- statement:
--   The Scalar Character Twist construction uses the has Val vp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean#L30-L43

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.hasVal_vp_iff (w : HeightOneSpectrum (𝓞 K)) (k : K) (r : ℚ) :
    HasVal_vp σ w (σ k) r ↔ k ≠ 0 ∧ (ordE w k : ℚ) = r * (eW w : ℚ) := by sorry
