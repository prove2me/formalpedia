-- Prove2me | Theorems.hex_3c.hex_f7.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTr_entries_mem
-- name    : GlobalTheory.CompanionTheory.LFUDom.antiTr_entries_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:39.526898+00:00
-- url     : https://prove2.me/theorems/3cf736df-7bca-52e1-85c6-a9a20a4e871f
-- title:
--   LFUDom: anti Tr entries mem
-- statement:
--   The LFUDom construction uses the anti Tr entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L55-L57

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.antiTr_entries_mem {A : Matrix (Fin 2) (Fin 2) F} (hA : ∀ a b, A a b ∈ 𝒪[F]) (a b : Fin 2) :
    antiTr A a b ∈ 𝒪[F] := by sorry
