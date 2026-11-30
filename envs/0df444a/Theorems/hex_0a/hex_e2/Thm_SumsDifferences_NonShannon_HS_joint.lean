-- Prove2me | Theorems.hex_0a.hex_e2.Thm_SumsDifferences_NonShannon_HS_joint
-- name    : SumsDifferences.NonShannon.HS_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:46:18.190233+00:00
-- url     : https://prove2.me/theorems/0ae25c41-01a3-534b-b2e2-251f24fcd2fa
-- title:
--   Non Shannon: HS joint
-- statement:
--   The Non Shannon construction uses the HS joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CompanionInequality.lean#L38-L67
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CompanionInequality.lean#L38-L67

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
universe u v
variable {ι G : Type*} [DecidableEq G] [Zero G]

theorem SumsDifferences.NonShannon.HS_joint {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G)
    {S T : Finset (Fin 5)} {j₀ : Fin 5} (hj₀ : j₀ ∈ S) (hT : S.image jidx ∪ {4} = T) :
    HS s p (jointFam v) S = HS s p v T := by sorry
