-- Prove2me | Theorems.hex_37.hex_d3.Thm_GlobalTheory_CompanionTheory_HeckeCosets_sum_eq
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.sum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:28.560355+00:00
-- url     : https://prove2.me/theorems/37d3bc28-827c-5483-a689-97add834a76f
-- title:
--   Hecke Cosets: sum eq
-- statement:
--   The Hecke Cosets construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L250-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L250-L281

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.sum_eq {ϖ ϖ' : Fˣ} {B B' : Finset F} (hR : Reps ϖ B) (hR' : Reps ϖ' B')
    (f : GL (Fin 2) F → ℂ) (hf : ∀ x ∈ integralGL F 2, ∀ g, f (g * x) = f g)
    {x : GL (Fin 2) F} (hx : x ∈ integralGL F 2) (g : GL (Fin 2) F) :
    ∑ b ∈ B, f (g * x * upm ϖ b) + f (g * x * dg2 1 ϖ) =
      ∑ b ∈ B', f (g * upm ϖ' b) + f (g * dg2 1 ϖ') := by sorry
