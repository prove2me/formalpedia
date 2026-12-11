-- Prove2me | solution 1 for OrientedProductFreeDichotomy.dic_inv_pf_card_le_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:08:13.113772+00:00
-- url     : https://prove2.me/submissions/53842053-c069-4f12-b525-419ad2c5d030

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_9e.hex_33.Thm_OrientedProductFreeDichotomy_cardFin_bijection
import Theorems.hex_1b.hex_8e.Thm_OrientedProductFreeDichotomy_cardFin_four_disjoint_le
import Theorems.hex_08.hex_f7.Thm_OrientedProductFreeDichotomy_cardFin_pos_exists
import Theorems.hex_10.hex_f2.Thm_OrientedProductFreeDichotomy_dic_inv_pf_four_sets_disjoint
import Theorems.hex_78.hex_64.Thm_OrientedProductFreeDichotomy_mu_inv_le_div_three

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (Aops : AbGroupOps (Fin n)) (z : Fin n)
    (hz2 : Aops.mul z z = Aops.one) (S : Fin n × Bool → Bool)
    (hInvPF : IsInvPF (dicOps Aops z hz2) (fun x => S x = true)) :
    let U : Fin n → Bool := fun a => S (a, false)
    let V : Fin n → Bool := fun a => S (a, true)
    2 * (cardFin U + cardFin V) ≤ n := by
  intro U V
  cases hVsz : cardFin V with
  | zero =>
    have hU_invPF : IsInvPF Aops.toGroupOps (fun a => U a = true) := by
      refine ⟨?_, ?_⟩
      · intro a b ha hb hab
        exact hInvPF.1 (a, false) (b, false) ha hb hab
      · intro a ha hia
        exact hInvPF.2 (a, false) ha hia
    have h3 := mu_inv_le_div_three Aops.toGroupOps U hU_invPF
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.mul_le_mul_right (cardFin U) (Nat.le_succ 2)) h3
  | succ k =>
    have hVpos : 0 < cardFin V := hVsz ▸ Nat.succ_pos k
    rcases cardFin_pos_exists V hVpos with ⟨v, hv⟩
    have h6 := dic_inv_pf_four_sets_disjoint Aops z hz2 (fun x => S x = true) hInvPF v hv
    rcases h6 with ⟨h1, h2, h3, h4, h5, h6⟩
    have hz_inv : Aops.inv z = z := inv_eq_of_mul_eq_one Aops.toGroupOps hz2
    let zV : Fin n → Bool := fun a => V (Aops.mul z a)
    let vU : Fin n → Bool := fun a => U (Aops.mul (Aops.inv v) a)
    let vUi : Fin n → Bool := fun a => U (Aops.mul v (Aops.inv a))
    have hCard_zV : cardFin zV = cardFin V :=
      cardFin_bijection V (Aops.mul z) (Aops.mul z)
        (fun a => by rw [← Aops.mul_assoc, hz2, Aops.one_mul])
        (fun a => by rw [← Aops.mul_assoc, hz2, Aops.one_mul])
    have hCard_vU : cardFin vU = cardFin U :=
      cardFin_bijection U (Aops.mul (Aops.inv v)) (Aops.mul v)
        (fun a => by rw [← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul])
        (fun a => by rw [← Aops.mul_assoc, Aops.inv_mul, Aops.one_mul])
    have hCard_vUi : cardFin vUi = cardFin U :=
      cardFin_bijection U (fun a => Aops.mul v (Aops.inv a)) (fun b => Aops.mul v (Aops.inv b))
        (fun a => by
          rw [inv_mul_rev Aops.toGroupOps, inv_inv Aops.toGroupOps,
              Aops.mul_comm a (Aops.inv v), ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul])
        (fun b => by
          rw [inv_mul_rev Aops.toGroupOps, inv_inv Aops.toGroupOps,
              Aops.mul_comm b (Aops.inv v), ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul])
    have hV_zV : ∀ a, V a = true → zV a = false := by
      intro a ha
      cases hza : zV a
      · rfl
      · exact False.elim (h1 a ha hza)
    have hV_vU : ∀ a, V a = true → vU a = false := by
      intro a ha
      cases hua : vU a
      · rfl
      · have heq : Aops.mul v (Aops.mul (Aops.inv v) a) = a := by
          rw [← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul]
        have hno := h2 (Aops.mul (Aops.inv v) a) hua
        rw [heq] at hno
        exact False.elim (hno ha)
    have hV_vUi : ∀ a, V a = true → vUi a = false := by
      intro a ha
      cases hua : vUi a
      · rfl
      · have heq : Aops.mul v (Aops.inv (Aops.mul v (Aops.inv a))) = a := by
          rw [inv_mul_rev Aops.toGroupOps, inv_inv Aops.toGroupOps,
              Aops.mul_comm a (Aops.inv v), ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul]
        have hno := h3 (Aops.mul v (Aops.inv a)) hua
        rw [heq] at hno
        exact False.elim (hno ha)
    have hzV_vU : ∀ a, zV a = true → vU a = false := by
      intro a hza
      cases hua : vU a
      · rfl
      · have heq : Aops.mul z (Aops.mul z a) = Aops.mul v (Aops.mul (Aops.inv v) a) := by
          rw [← Aops.mul_assoc, hz2, Aops.one_mul, ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul]
        exact False.elim (h4 (Aops.mul z a) (Aops.mul (Aops.inv v) a) hza hua heq)
    have hzV_vUi : ∀ a, zV a = true → vUi a = false := by
      intro a hza
      cases hua : vUi a
      · rfl
      · have heq : Aops.mul z (Aops.mul z a) = Aops.mul v (Aops.inv (Aops.mul v (Aops.inv a))) := by
          rw [← Aops.mul_assoc, hz2, Aops.one_mul, inv_mul_rev Aops.toGroupOps,
              inv_inv Aops.toGroupOps, Aops.mul_comm a (Aops.inv v),
              ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul]
        exact False.elim (h5 (Aops.mul z a) (Aops.mul v (Aops.inv a)) hza hua heq)
    have hvU_vUi : ∀ a, vU a = true → vUi a = false := by
      intro a hua
      cases huia : vUi a
      · rfl
      · have heq : Aops.mul v (Aops.mul (Aops.inv v) a) =
            Aops.mul v (Aops.inv (Aops.mul v (Aops.inv a))) := by
          rw [← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul, inv_mul_rev Aops.toGroupOps,
              inv_inv Aops.toGroupOps, Aops.mul_comm a (Aops.inv v),
              ← Aops.mul_assoc, Aops.mul_inv, Aops.one_mul]
        exact False.elim (h6 (Aops.mul (Aops.inv v) a) (Aops.mul v (Aops.inv a)) hua huia heq)
    have h4le := cardFin_four_disjoint_le V zV vU vUi hV_zV hV_vU hV_vUi hzV_vU hzV_vUi hvU_vUi
    rw [hCard_zV, hCard_vU, hCard_vUi] at h4le
    rw [← hVsz]
    have hEqSum : 2 * (cardFin U + cardFin V) = cardFin V + cardFin V + cardFin U + cardFin U := by
      calc 2 * (cardFin U + cardFin V)
          = (cardFin U + cardFin V) + (cardFin U + cardFin V) := Nat.two_mul _
        _ = (cardFin V + cardFin U) + (cardFin V + cardFin U) := by rw [Nat.add_comm (cardFin U) (cardFin V)]
        _ = ((cardFin V + cardFin U) + cardFin V) + cardFin U := (Nat.add_assoc _ _ _).symm
        _ = (cardFin V + (cardFin U + cardFin V)) + cardFin U := by rw [Nat.add_assoc (cardFin V) (cardFin U) (cardFin V)]
        _ = (cardFin V + (cardFin V + cardFin U)) + cardFin U := by rw [Nat.add_comm (cardFin U) (cardFin V)]
        _ = ((cardFin V + cardFin V) + cardFin U) + cardFin U := by rw [Nat.add_assoc (cardFin V) (cardFin V) (cardFin U)]
    rw [hEqSum]
    exact h4le
