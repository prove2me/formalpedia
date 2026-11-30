-- Prove2me | Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_omMap_comp
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:04.429277+00:00
-- url     : https://prove2.me/theorems/1e813aa2-6679-57ff-9826-434ce3ef46b2
-- title:
--   Surjection Onto H4: om Map comp
-- statement:
--   The Surjection Onto H4 construction uses the om Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L92-L105

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [CommRing K] {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) (a : ℕ) (ω : Om K A a) :
    omMap χ a (omMap φ a ω) = omMap (χ.comp φ) a ω := by sorry
