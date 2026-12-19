-- Prove2me | Theorems.hex_0a.hex_11.Thm_MixedPB_proposition_10_value_based_profile_unique
-- name    : MixedPB.proposition_10_value_based_profile_unique
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:16.945013+00:00
-- url     : https://prove2.me/theorems/0a11f5a3-8b98-5a61-8013-2b44078e0581
-- title:
--   Proposition 10 — uniqueness of the Value-Based budget profile
-- statement:
--   Fix voters, a singleton pre-selected project and its cost/supporters, the instance and MES budgets, and a threshold $v^*\le n-|N_p|$. Across the full class of finite project carriers realizing exactly those data, any pre-allocation method whose voter-budget profile is constant on the class and whose every MES outcome guarantees $\alpha_v$-budget Strong EJR+ must equal the Value-Based budget profile.
--
--   Differences from the source:
--   - reading: the class $\mathcal I$ → it fixes $N,p,c(p),N_p,v^*,B_{MES},B$ while allowing the remaining finite project carrier, approvals, and costs to vary; reason: these are exactly the data the statement and proof hold fixed.
--   - reading: “M only uses the fixed information” → M's payment and voter-budget profiles are constant across the class; reason: this is the operational content used by the adversarial-instance proof.
--   - reading: “achieves alpha_v-Strong EJR+” → every terminal MES run satisfies alpha_v-budget Strong EJR+ up to any project; reason: positive results quantify over all tie-breakings.
--   - encoding: cost satisfaction → the positive general-satisfaction structure with $\mu(p)=c(p)$; reason: Definition 11 then specializes exactly to the proof's formula.
--   - encoding: a claim about the instances of $\mathcal I$ → the hypothesis that $\mathcal I$ is nonempty, with the method and Value-Based profiles as single vectors; reason: on an empty class (for example a $v^*$ that is not a realizable supporter count) the source claim is vacuous, while the Lean equation between two fixed vectors would be false.
-- source:
--   arXiv:2606.23320v2, Proposition 10, PDFs 33-34

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

universe u

namespace MixedPB

/-- One member of Proposition 10's class; project carriers may vary between members. -/
structure FixedDataMember (n : ℕ) where
  P : Type u
  fintypeP : Fintype P
  decEqP : DecidableEq P
  I : @Instance n P fintypeP decEqP
  p : P

def IsFixedDataMember {n : ℕ} (N_p : Finset (Fin n))
    (B pCost B_MES vstar : ℝ) (J : FixedDataMember n) : Prop :=
  letI := J.fintypeP
  letI := J.decEqP
  J.I.budget = B ∧ J.I.cost J.p = pCost ∧ supporters J.I J.p = N_p ∧
    (∃ q : J.P, q ≠ J.p) ∧
    IsThresholdValue J.I J.I.cost B_MES {J.p} vstar

def fixedValuePayment {n : ℕ} (N_p : Finset (Fin n))
    (pCost vstar : ℝ) (i : Fin n) : ℝ :=
  if i ∈ N_p then pCost / max (N_p.card : ℝ) vstar else 0

def costGeneral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) : GeneralSatisfaction I := ⟨I.cost, I.cost_pos⟩

/-- Proposition 10, PDFs 33–35, under the fixed-data/constant-profile reading.
Every project carrier in the class is allowed, every MES tie-breaking is quantified,
and the conclusion is equality with the Value-Based voter-budget profile. -/
theorem proposition_10_value_based_profile_unique
    (n : ℕ) (hn : 0 < n) (N_p : Finset (Fin n)) (hNp : N_p.Nonempty)
    (B pCost B_MES vstar : ℝ)
    (hB : 0 < B) (hc : 0 < pCost) (hmes : pCost ≤ B_MES)
    (hv0 : 0 ≤ vstar) (hv : vstar ≤ n - N_p.card)
    (C : Set (FixedDataMember n))
    (hclass : ∀ J, J ∈ C ↔ IsFixedDataMember N_p B pCost B_MES vstar J)
    (hCne : C.Nonempty)
    (bV bM πM : Fin n → ℝ) (αv : ℝ)
    (hV : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B)
        (fixedValuePayment N_p pCost vstar) bV ∧
      IsMinimumVoterBudgetShare J.I (fixedValuePayment N_p pCost vstar) bV αv)
    (hmethod : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B) πM bM)
    (hguarantee : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      ∀ Pstar, IsCostMESOutcome J.I {J.p} bM Pstar →
        StrongEJRPlus J.I (costGeneral J.I) αv Pstar) :
    bM = bV := by sorry

end MixedPB
