-- Prove2me | Theorems.hex_3c.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_exists_finset_cosets_b363a75a90db
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_exists_finset_cosets_b363a75a90db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:26.574505+00:00
-- url     : https://prove2.me/theorems/3c011dde-7395-53ab-92f2-f51a914e7104
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep exists finset cosets b363a75a90db: P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep exists finset cosets b363a75a90db
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep exists finset cosets b363a75a90db construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep exists finset cosets b363a75a90db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L25-L34

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_4e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompactStatement
import Definitions.hex_17.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecompStatement
import Definitions.hex_c1.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicBlockEmbeddingCompactStatement
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_37.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EvaluationMap
import Definitions.hex_b0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviPartsCommute
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_CongruenceIndex_exists_finset_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Sep
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.KInf GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped Pointwise

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_exists_finset_cosets_b363a75a90db {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Set G}
    (hK : IsCompact K) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ C : Finset G, (C : Set G) ⊆ K ∧ ∀ k ∈ K, ∃ c ∈ C, ∃ u ∈ U, k = c * u := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Sep».«exists_finset_cosets» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_exists_finset_cosets_b363a75a90db
