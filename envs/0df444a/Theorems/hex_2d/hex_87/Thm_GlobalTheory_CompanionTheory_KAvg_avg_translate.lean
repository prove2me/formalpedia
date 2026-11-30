-- Prove2me | Theorems.hex_2d.hex_87.Thm_GlobalTheory_CompanionTheory_KAvg_avg_translate
-- name    : GlobalTheory.CompanionTheory.KAvg.avg_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:38.737131+00:00
-- url     : https://prove2.me/theorems/2d87c34f-8b70-506d-9367-b76fb788ecb0
-- title:
--   KAvg: avg translate
-- statement:
--   The KAvg construction uses the avg translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabFiniteIndexOfSmooth.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabFiniteIndexOfSmooth.lean#L39-L56

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Definitions.hex_a4.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabFiniteIndexOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KAvg
open GlobalTheory.OrbitAvg
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.KAvg.avg_translate (ρ : Representation ℂ G V) (K : Subgroup G) {x : V}
    (hx : (stab ρ K x).FiniteIndex) (k : K) : avg ρ K (ρ (k : G) x) = avg ρ K x := by sorry
