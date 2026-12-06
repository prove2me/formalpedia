-- Prove2me | Theorems.hex_32.hex_a1.Thm_GlobalTheory_BadCount_bad_part_le_locShare
-- name    : GlobalTheory.BadCount.bad_part_le_locShare
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:32:40.023818+00:00
-- url     : https://prove2.me/theorems/32a1605f-79f0-5255-a0ff-d8de35fa47e9
-- title:
--   Bad Count: bad part le loc Share
-- statement:
--   The Bad Count construction uses the bad part le loc Share property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadPartDimLeSumLocalSharesWhittaker.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadPartDimLeSumLocalSharesWhittaker.lean#L12-L34

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Definitions.hex_5b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenInfKerLeOfSemidirectSplitStatement
import Definitions.hex_27.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSumsStatement
import Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacterStatement
import Definitions.hex_e7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadPartDimLeSumLocalSharesWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.bad_part_le_locShare : ∀ (D : D7) (Γ V : Type) [Group Γ] [Finite Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (π : Γ →* G0g D.nd) (ι : G0g D.nd →* Γ), IsSplit π ι → ∀ (ρ : Representation ℂ Γ V) (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ), IsWhit D P lam ψ → ∀ (lamb : P.comap π →* ℂˣ), (∀ γ : P.comap π, lamb γ = lam ⟨π γ, γ.2⟩) → ∀ (H : Fin 2 → Subgroup (G0g D.nd)), (∀ k, IsHalf D k (H k)) → ∀ (n : Fin 2 → ℕ) (c : ℝ), (∀ k, EmbReg ρ ((H k).comap π) (n k)) → (∀ k, (n k : ℝ) * Nat.card ((H k).comap π) ≤ c * Nat.card (P.comap π) * finrank ℂ (eig ρ (P.comap π) lamb)) → ∀ ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ, (∀ k, ψ₀ k ≠ 1) → ∃ S : ∀ k : Fin 2, Finset (Tup D k), (∀ k, ∀ t ∈ S k, ¬ goodAt D k t) ∧ (finrank ℂ (eig ρ (P.comap π) lamb ⊓ LinearMap.ker (Representation.asAlgebraHom (ρ.comp ι : Representation ℂ (G0g D.nd) V) D.ntypes.e0) : Submodule ℂ V) : ℝ) ≤ c * (locShare D (fun k _ => eUk D k (ψ₀ k)) 0 (S 0) + locShare D (fun k _ => eUk D k (ψ₀ k)) 1 (S 1)) * finrank ℂ (eig ρ (P.comap π) lamb) := by sorry
