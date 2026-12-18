-- Prove2me | solution 1 for ProperEqExtensive.Sec21.expUtil_eq_U
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:02:36.742661+00:00
-- url     : https://prove2.me/submissions/4b06cea5-564b-4606-9a29-9ed133d658fd

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame

theorem key {n : ℕ} {κ : Fin n → Type} [∀ j, Fintype (κ j)] (V : ∀ j, Finset (κ j → ℝ))
    (π : ∀ j, ↥(V j) → ℝ) (L : List (ℝ × (∀ j, κ j))) :
    ∑ s : (∀ j, ↥(V j)), (∏ j, π j (s j)) * (L.map (fun t => t.1 * ∏ j, (s j : κ j → ℝ) (t.2 j))).sum =
      (L.map (fun t => t.1 * ∏ j, ∑ a : ↥(V j), π j a * (a : κ j → ℝ) (t.2 j))).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]; ring

theorem expUtil_eq_U' (Γ : EFG) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) :
    Γ.toVGame.toNF.expUtil i π = Γ.U i (fun j => Γ.toVGame.expect π j) := by
  have hexp : ∀ j σ, Γ.toVGame.expect π j σ =
      ∑ a : ↥(Γ.toVGame.V j), π j a * (a : Fin (Γ.T j).m → ℝ) σ := by
    intro j σ; unfold VGame.expect; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : Γ.U i (fun j => Γ.toVGame.expect π j) =
      ((Γ.terms.map (fun t => ((t.pay i : ℝ), t.seq))).map
        (fun t => t.1 * ∏ j, ∑ a : ↥(Γ.toVGame.V j), π j a * (a : Fin (Γ.T j).m → ℝ) (t.2 j))).sum := by
    unfold EFG.U; rw [List.map_map]; simp only [Function.comp_def, hexp]
  have h2 : Γ.toVGame.toNF.expUtil i π = ∑ s : (∀ j, ↥(Γ.toVGame.V j)), (∏ j, π j (s j)) *
      ((Γ.terms.map (fun t => ((t.pay i : ℝ), t.seq))).map
        (fun t => t.1 * ∏ j, (s j : Fin (Γ.T j).m → ℝ) (t.2 j))).sum := by
    unfold NFGame.expUtil
    congr 1
    · ext; simp
    · funext s
      congr 1
      rw [List.map_map]; rfl
  rw [h1, h2, key]

end ProperEqExtensive.Sec21

open ProperEqExtensive NFGame in
theorem solution (Γ : EFG) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) :
    Γ.toVGame.toNF.expUtil i π = Γ.U i (fun j => Γ.toVGame.expect π j) :=
  ProperEqExtensive.Sec21.expUtil_eq_U' Γ i π
