-- Prove2me | Theorems.hex_1c.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_add_bc9f3139db7b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_add_bc9f3139db7b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:26.941484+00:00
-- url     : https://prove2.me/theorems/1c0141c7-d88d-58cd-b111-dc58f76f092a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Rank One msum add bc9f3139db7b: P2 M Global Theory Companion Theory Hypotheses  Rank One msum add bc9f3139db7b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Rank One msum add bc9f3139db7b construction uses the P2 M Global Theory Companion Theory Hypotheses  Rank One msum add bc9f3139db7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L232-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L232-L234

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.JHMult GlobalTheory.LocGL.SupportRing GlobalTheory.LocGL.UnramSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
open MvPolynomial GlobalTheory.SmGL.Segment

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_add_bc9f3139db7b (a b : Segment k →₀ ℕ) : msum (a + b) = msum a + msum b := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«RankOne».«msum_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_msum_add_bc9f3139db7b
