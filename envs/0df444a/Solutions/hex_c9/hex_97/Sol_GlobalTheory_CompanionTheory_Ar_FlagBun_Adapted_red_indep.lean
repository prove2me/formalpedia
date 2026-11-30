-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.red_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:45.593347+00:00
-- url     : https://prove2.me/submissions/500dc65b-a0c5-4ba5-994f-ee66819019b6

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (D Ee : ι → Fin r → R)
    (h : ∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) :
    LinearIndependent (ResidueField R) (fun l i => residue R (D l i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hi : ∀ i, ∑ l', c l' * residue R (D l' i) = 0 := by
    intro i
    have := congrFun hc i
    simpa [Finset.sum_apply] using this
  have hδ : ∀ l', residue R (∑ i, Ee l i * D l' i) = if l = l' then 1 else 0 := by
    intro l'
    rw [h l l']
    split_ifs <;> simp
  calc c l = ∑ l', c l' * (if l = l' then 1 else 0) := by simp
    _ = ∑ l', c l' * ∑ i, residue R (Ee l i) * residue R (D l' i) := by
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [← hδ l', map_sum]
        simp only [map_mul]
    _ = ∑ i, residue R (Ee l i) * ∑ l', c l' * residue R (D l' i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l' _ => ?_
        ring
    _ = 0 := by simp [hi]
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
