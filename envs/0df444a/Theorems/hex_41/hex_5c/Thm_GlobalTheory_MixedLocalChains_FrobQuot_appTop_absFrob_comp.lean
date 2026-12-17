-- Prove2me | Theorems.hex_41.hex_5c.Thm_GlobalTheory_MixedLocalChains_FrobQuot_appTop_absFrob_comp
-- name    : GlobalTheory.MixedLocalChains.FrobQuot.appTop_absFrob_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:10.632773+00:00
-- url     : https://prove2.me/theorems/415ca010-1c4f-50c9-8e21-7c7ba67666da
-- title:
--   Frob Quot: app Top abs Frob comp
-- statement:
--   The Frob Quot construction uses the app Top abs Frob comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobCokernelSmulHomPow.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobCokernelSmulHomPow.lean#L66-L72

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.FrobQuot

theorem GlobalTheory.MixedLocalChains.FrobQuot.appTop_absFrob_comp (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (hp : (p : Γ((fibI p B).subscheme, ⊤)) = 0)
    (f : Γ(B.X, ⊤)) :
    (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp ≫ (fibI p B).subschemeι).appTop f =
      ((fibI p B).subschemeι.appTop f) ^ p := by sorry
