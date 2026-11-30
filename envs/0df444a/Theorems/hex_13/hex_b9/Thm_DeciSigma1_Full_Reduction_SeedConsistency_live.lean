-- Prove2me | Theorems.hex_13.hex_b9.Thm_DeciSigma1_Full_Reduction_SeedConsistency_live
-- name    : DeciSigma1.Full.Reduction.SeedConsistency.live
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:11:04.492502+00:00
-- url     : https://prove2.me/theorems/13b908eb-2475-4c66-be9f-fb57e5e7267f
-- title:
--   Seed Consistency: live
-- statement:
--   The Seed Consistency construction uses the live property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Full/Reduction/Realization.lean#L358-L364
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Full/Reduction/Realization.lean#L358-L364

module
public import Definitions.hex_ff.hex_24.Def_LeanPool_DeciSigma1_Full_Models_RegularCones
public import Definitions.hex_68.hex_df.Def_LeanPool_DeciSigma1_Full_Basic
public import Definitions.hex_32.hex_8f.Def_LeanPool_DeciSigma1_Full_Closure_Automata
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Basic
public import Definitions.hex_25.hex_0d.Def_LeanPool_DeciSigma1_Full_Reduction_Realization
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Full DeciSigma1.Full.Reduction
open DeciSigma1.Constraints DeciSigma1.Full.Closure
open DeciSigma1.Semantics DeciSigma1.Automata
variable {n k : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {c : Fin n → Bool} {Γ : List (LitT n V)}

theorem DeciSigma1.Full.Reduction.SeedConsistency.live (hs : ∃ ρ, SatT c ρ Γ) {A B : Fin k → Closure.Config n V}
    (h : SeedConsistency c Γ A B) (i : Fin k) : Live c Γ (A i) := by sorry
