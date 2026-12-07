-- Prove2me | Theorems.hex_3f.hex_0d.Thm_GlobalTheory_CompanionTheory_LFUDom_LatChar_exists_lattice_witness
-- name    : GlobalTheory.CompanionTheory.LFUDom.LatChar.exists_lattice_witness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:43.579644+00:00
-- url     : https://prove2.me/theorems/3f0d417a-9493-5516-886f-fd8ebf315cef
-- title:
--   Lat Char: exists lattice witness
-- statement:
--   The Lat Char construction uses the exists lattice witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeCharacterIntegralZero.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeCharacterIntegralZero.lean#L31-L62

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_5e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZero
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
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom GlobalTheory.CompanionTheory.LFUDom.LatChar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.LatChar.exists_lattice_witness {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) (A : GL (Fin 2) F)
    (hA : ¬ ∀ b, ((A⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 b ∈ 𝒪[F]) :
    ∃ y : Fin 2 → F, (∀ i, ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ y) i ∈ 𝒪[F]) ∧ ψ (-y 1) ≠ 1 := by sorry
