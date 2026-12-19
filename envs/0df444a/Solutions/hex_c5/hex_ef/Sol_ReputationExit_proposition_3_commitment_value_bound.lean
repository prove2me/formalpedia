-- Prove2me | solution 1 for ReputationExit.proposition_3_commitment_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:47.526837+00:00
-- url     : https://prove2.me/submissions/da8088cf-266e-4186-820e-1b2b79f94e4a

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.P3XAux

open Set

theorem xi_bound_main {R Y : Type*} (E : Env R Y) (cstar : E.C) (ξ m : ℝ)
    (hξ : 0 < ξ) (hne : (E.resp (PMF.pure cstar)).Nonempty)
    (hsurv : ∀ r ∈ E.resp (PMF.pure cstar), E.surv r cstar = 1 - ξ)
    (hpay : ∀ r ∈ E.resp (PMF.pure cstar), (1 - ξ) * m ≤ E.pay r cstar) :
    (∀ r ∈ E.resp (PMF.pure cstar), E.repeatedValue 1 r cstar = E.pay r cstar / ξ) ∧
    m * (1 - ξ) / ξ ≤ E.lowerResp 1 cstar ∧
    (BddAbove (range (E.lowerResp 1)) → m * (1 - ξ) / ξ ≤ E.lowerStackelberg 1) := by
  have hrv : ∀ r ∈ E.resp (PMF.pure cstar), E.repeatedValue 1 r cstar = E.pay r cstar / ξ := by
    intro r hr
    unfold Env.repeatedValue
    rw [hsurv r hr]
    congr 1
    ring
  have hlow : m * (1 - ξ) / ξ ≤ E.lowerResp 1 cstar := by
    unfold Env.lowerResp
    apply le_csInf (hne.image _)
    rintro _ ⟨r, hr, rfl⟩
    show _ ≤ E.repeatedValue 1 r cstar
    rw [hrv r hr]
    apply div_le_div_of_nonneg_right _ hξ.le
    linarith [hpay r hr]
  refine ⟨hrv, hlow, fun hb => hlow.trans ?_⟩
  exact le_csSup hb ⟨cstar, rfl⟩

end ReputationExit.P3XAux


open Set ReputationExit in
theorem solution {R Y : Type*} (E : Env R Y) (cstar : E.C) (ξ m : ℝ)
    (hξ : 0 < ξ) (hne : (E.resp (PMF.pure cstar)).Nonempty)
    (hsurv : ∀ r ∈ E.resp (PMF.pure cstar), E.surv r cstar = 1 - ξ)
    (hpay : ∀ r ∈ E.resp (PMF.pure cstar), (1 - ξ) * m ≤ E.pay r cstar) :
    (∀ r ∈ E.resp (PMF.pure cstar), E.repeatedValue 1 r cstar = E.pay r cstar / ξ) ∧
    m * (1 - ξ) / ξ ≤ E.lowerResp 1 cstar ∧
    (BddAbove (Set.range (E.lowerResp 1)) → m * (1 - ξ) / ξ ≤ E.lowerStackelberg 1) :=
  ReputationExit.P3XAux.xi_bound_main E cstar ξ m hξ hne hsurv hpay
