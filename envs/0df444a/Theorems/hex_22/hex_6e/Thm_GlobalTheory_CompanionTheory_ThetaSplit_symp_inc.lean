-- Prove2me | Theorems.hex_22.hex_6e.Thm_GlobalTheory_CompanionTheory_ThetaSplit_symp_inc
-- name    : GlobalTheory.CompanionTheory.ThetaSplit.symp_inc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:46.626732+00:00
-- url     : https://prove2.me/theorems/226e1b0d-4a4a-552f-96de-7cfe3a0c342a
-- title:
--   Theta Split: symp inc
-- statement:
--   The Theta Split construction uses the symp inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/SeesawThetaDualPair.lean#L46-L52

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_ca.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPair
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSplit
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
omit [DecidableEq α] [DecidableEq β]

theorem GlobalTheory.CompanionTheory.ThetaSplit.symp_inc [Module.Finite F E] (c : E →ₐ[F] E) (ξ : E) (JA : Matrix α α E) (JB : Matrix β β E)
    (x y : Matrix α β E) :
    symp (cA A c) ((1 : A) ⊗ₜ[F] ξ) (JA.map (inc (F := F) A)) (JB.map (inc (F := F) A)) (x.map (inc (F := F) A))
      (y.map (inc (F := F) A)) = algebraMap F A (symp c ξ JA JB x y) := by sorry
