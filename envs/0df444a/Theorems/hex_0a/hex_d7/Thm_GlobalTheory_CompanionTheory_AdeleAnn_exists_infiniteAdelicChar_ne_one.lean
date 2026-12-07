-- Prove2me | Theorems.hex_0a.hex_d7.Thm_GlobalTheory_CompanionTheory_AdeleAnn_exists_infiniteAdelicChar_ne_one
-- name    : GlobalTheory.CompanionTheory.AdeleAnn.exists_infiniteAdelicChar_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:47.906664+00:00
-- url     : https://prove2.me/theorems/0ad71216-2997-5a8c-9c94-c34cf694a555
-- title:
--   Adele Ann: exists infinite Adelic Char ne one
-- statement:
--   The Adele Ann construction uses the exists infinite Adelic Char ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionHeisenbergInvariant.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionHeisenbergInvariant.lean#L18-L20

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_ed.hex_19.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInfiniteAdelicCharNeOne
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorialTendstoZero
import Definitions.hex_a2.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryAnnihilator
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Theorems.hex_86.hex_00.Thm_UpperTheory_Reformulated_B_Rd3_exists_infiniteAdelicChar_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleAnn
open GroundTheory.Global
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdeleAnn.exists_infiniteAdelicChar_ne_one (w : InfinitePlace F) :
    ∃ z : w.Completion, infiniteAdelicChar F w z ≠ 1 := by sorry
