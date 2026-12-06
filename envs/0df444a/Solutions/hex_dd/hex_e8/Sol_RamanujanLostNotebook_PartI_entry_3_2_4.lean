-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:49.116376+00:00
-- url     : https://prove2.me/submissions/2e0b570e-01ce-462a-ac4e-659db43054b0

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_a3.hex_46.Def_RamanujanLostNotebook_PartI_ch03_ch03RRC
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_4`

Title: Differential equation for the reciprocal normalized fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.4, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4` (`∃ c', HasDerivAt C c' q ∧ 5 * q * c' = (1 - fm q ^ 5 / fm (q ^ 5)) * C q`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the node states `DifferentiableAt ℂ ch03RRC q` and uses `deriv ch03RRC q`; rnote gives an existential `HasDerivAt` witness (use `HasDerivAt.deriv`).
Difference: platform `ch03RRC = 1 / ch03RRF` versus rnote `RNotes.PartI.Chapter03.C = 1 / F`; because a derivative is taken, the two functions must agree on a neighbourhood of `q` (they agree on the open unit disk once `ch03RRF = F` there).
Difference: platform `ch03RRF q` is `ch03SequenceValue` (chosen limit, `0` if divergent) of the forward-continuant convergents `ch03Convergent (fun k => q ^ k)`; rnote `RNotes.PartI.Chapter03.F q` is `limUnder` of the backward-evaluated approximants `Fapprox q n = 1 / cfTail q n 0`. Bridge material: `RNotes.PartI.Chapter03.RRConvergentBridge.K` (forward continuant), `RRConvergentBridge.Fapprox_eq_schur_of_regular`, `RRConvergentBridge.eventually_Fapprox_eq_schur`,
`RRConvergentBridge.Fapprox_tendsto_H_div_G`, `RRConvergentBridge.F_eq_H_div_G`; index alignment of the platform convergent with `Fapprox` is unchecked.
Difference: platform `eulerF` versus rnote `fm = RNotes.qPochhammerInfinity q q` (same product).
Difference: extra conjuncts `ch03RRF q ≠ 0` (rnote `RNotes.PartI.Chapter03.RRBridge.F_ne`), `ch03RRConverges q`, `eulerF (q ^ 5) ≠ 0`, two `Multipliable` facts.
-/
namespace RamanujanLostNotebook.PartI

open Filter Topology
open RNotes.PartI.Chapter03 (F C G H)
open RNotes.PartI.Chapter03.RRConvergentBridge

-- The special initial value B_{-1} = 0 is handled in the base case.
-- At depth n+1 all four components are ordinary shifted continuants.
private theorem entry324_continuants (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n + 1) =
      ((K q 0 (n + 1), K q 0 (n + 2)),
       (K q 1 n, K q 1 (n + 1))) := by
  induction n with
  | zero =>
      norm_num [ch03Continuants, K]
  | succ n ih =>
      change
        (((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).1.1),
         ((ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2,
          (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.2 +
            q ^ (n + 1 + 1) *
              (ch03Continuants (fun k : ℕ => q ^ k) (n + 1)).2.1)) =
        ((K q 0 (n + 1 + 1), K q 0 (n + 1 + 2)),
         (K q 1 (n + 1), K q 1 (n + 2)))
      rw [ih]
      simp only [K_step q 0 (n + 1), K_step q 1 n, Nat.zero_add,
        show 1 + n + 1 = n + 1 + 1 by omega]

private theorem entry324_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      K q 1 n / K q 0 (n + 1) := by
  cases n with
  | zero =>
      simp [ch03Convergent, ch03Continuants, K]
  | succ n =>
      unfold ch03Convergent
      rw [entry324_continuants q n]

private theorem entry324_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (nhds (H q / G q)) := by
  have hf : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => K q 1 n / K q 0 (n + 1)) := by
    funext n
    exact entry324_convergent q n
  rw [hf]
  simpa only [K_eq_rrPolyH, K_eq_rrPoly] using schur_quotient_tendsto q hq

private theorem entry324_RRF_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = F q := by
  classical
  rw [F_eq_H_div_G q hq]
  unfold ch03RRF ch03SequenceValue
  have he : ∃ z : ℂ, Tendsto (ch03Convergent (fun k : ℕ => q ^ k))
      atTop (nhds z) := ⟨H q / G q, entry324_tendsto q hq⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) (entry324_tendsto q hq)

private theorem entry324_RRC_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRC q = C q := by
  change 1 / ch03RRF q = 1 / F q
  rw [entry324_RRF_eq q hq]

private theorem entry324_converges (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRConverges q := by
  unfold ch03RRConverges
  rw [entry324_RRF_eq q hq, F_eq_H_div_G q hq]
  exact entry324_tendsto q hq

private theorem entry324_RRC_eventuallyEq (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRC =ᶠ[nhds q] C := by
  have hqball : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hball : Metric.ball (0 : ℂ) 1 ∈ nhds q :=
    Metric.isOpen_ball.mem_nhds hqball
  filter_upwards [hball] with z hz
  have hzball : ‖z‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  exact entry324_RRC_eq z hzball

private theorem entry324_euler_eq (z : ℂ) :
    eulerF z = RNotes.PartI.Chapter03.fm z := by
  rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartI.Chapter03 (F C G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (DifferentiableAt ℂ ch03RRC q) ∧
    (ch03RRF q ≠ 0) ∧
    (ch03RRConverges q) ∧
    ((eulerF (q ^ 5)) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k)) ∧
    (5 * q * deriv ch03RRC q = (1 - eulerF q ^ 5 / eulerF (q ^ 5)) * ch03RRC q) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hF : ch03RRF q ≠ 0 := by
    rw [entry324_RRF_eq q hq]
    exact F_ne_zero_disk q hq
  have hE : eulerF (q ^ 5) ≠ 0 := by
    rw [entry324_euler_eq]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h5 h5
  have hm : Multipliable (fun k : ℕ => 1 - q * q ^ k) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  have hm5 : Multipliable (fun k : ℕ => 1 - (q ^ 5) * (q ^ 5) ^ k) :=
    (RNotes.qPochhammer_converges (q ^ 5) (q ^ 5) h5).multipliable
  obtain ⟨d, hd, heq⟩ :=
    RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 q hq
  have hD : HasDerivAt ch03RRC d q :=
    hd.congr_of_eventuallyEq (entry324_RRC_eventuallyEq q hq)
  refine ⟨hD.differentiableAt, hF, entry324_converges q hq, hE, hm, hm5, ?_⟩
  rw [hD.deriv, entry324_RRC_eq q hq, entry324_euler_eq, entry324_euler_eq]
  exact heq
