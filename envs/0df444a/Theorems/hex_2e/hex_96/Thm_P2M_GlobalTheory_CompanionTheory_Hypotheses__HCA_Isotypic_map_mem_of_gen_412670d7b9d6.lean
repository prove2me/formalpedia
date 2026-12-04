-- Prove2me | Theorems.hex_2e.hex_96.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_map_mem_of_gen_412670d7b9d6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_map_mem_of_gen_412670d7b9d6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:57.583591+00:00
-- url     : https://prove2.me/theorems/2e96adf8-a99e-5b0b-9a9e-a7cb84a157ed
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic map mem of gen 412670d7b9d6: P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic map mem of gen 412670d7b9d6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic map mem of gen 412670d7b9d6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic map mem of gen 412670d7b9d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L98-L115

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Isotypic
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_map_mem_of_gen_412670d7b9d6 {Y S S' : Submodule ℂ H} (hSY : sSup (isoGens G π S) ≤ Y) (h : S' ∈ isoGens G π S)
    (D : Y →ₗ[ℂ] H) (hD : ∀ k ∈ maxCpt G, ∀ y y' : Y, (y' : H) = π k y → D y' = π k (D y))
    (hS : IsKStable G π S) {x : H} (hx : x ∈ S') (hxY : x ∈ Y) : D ⟨x, hxY⟩ ∈ Y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Isotypic».«map_mem_of_gen» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_map_mem_of_gen_412670d7b9d6
