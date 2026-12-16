-- Prove2me | solution 1 for RamanujanPetersson.FibBoundB.exists_line_range_eq_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:10:38.363214+00:00
-- url     : https://prove2.me/submissions/770a6e5f-0731-49d2-8467-8fccf4db22b8

import Mathlib
import Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G]
    (ρ : Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))))) :
    ∃ (s : K)
      (w : proChart (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial (Fin 2) K) →+*
        proChart K[X] (RatFunc K) K[X])
      (i : Pi1 K[X] (RatFunc K) →* Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))),
      (∀ a : MvPolynomial (Fin 2) K, w (algebraMap (MvPolynomial (Fin 2) K) _ a) =
        algebraMap K[X] _ (MvPolynomial.aeval ![C s * X, X] a)) ∧
      (∀ (σ : Pi1 K[X] (RatFunc K))
        (b : proChart (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial (Fin 2) K)),
        w (i σ • b) = σ • w b) ∧
      (ρ.comp i).range = ρ.range := by
  obtain ⟨M, hM, -, hfix⟩ := RamanujanPetersson.Lefschetz.exists_unramSet_fix (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K)) ρ.ker hρ ∅ (fun x hx => absurd hx (Finset.notMem_empty x))
  have hMU : M ≤ maxUnram (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) :=
    RamanujanPetersson.Lefschetz.le_maxUnram_of_mem hM
  have := hM.1
  have := hM.2.1
  have hker : ∀ σ, RamanujanPetersson.Lefschetz.resPt (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      hMU σ = 1 → ρ σ = 1 :=
    fun σ hσ => MonoidHom.mem_ker.1 (hfix σ (RamanujanPetersson.Lefschetz.fix_of_resPt_eq_one hMU hσ))
  obtain ⟨s, hs⟩ := RamanujanPetersson.FibBoundB.goodLine_main M hM.2.2 hMU
  let : Algebra (MvPolynomial (Fin 2) K) K[X] := (RamanujanPetersson.FibBoundB.slopeHom K s).toAlgebra
  obtain ⟨w, hw⟩ := RamanujanPetersson.FibBoundB.exists_pullPt_line2 s
  refine ⟨s, w, RamanujanPetersson.EtArithB3.iStar w hw, fun a => ?_,
    RamanujanPetersson.EtArithB3.iStar_spec w hw,
    RamanujanPetersson.FibBoundB.range_comp_eq_of_surj hMU ρ hker (RamanujanPetersson.EtArithB3.iStar w hw)
      (hs rfl w hw)⟩
  rw [hw a]
  refine congrArg _ ?_
  change RamanujanPetersson.FibBoundB.slopeHom K s a = _
  refine RingHom.congr_fun (f := RamanujanPetersson.FibBoundB.slopeHom K s)
    (g := (MvPolynomial.aeval ![C s * X, X] : MvPolynomial (Fin 2) K →ₐ[K] K[X]).toRingHom)
    (MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)) a
  · rw [RamanujanPetersson.FibBoundB.slopeHom_C]; simp
  · fin_cases j
    · exact (RamanujanPetersson.FibBoundB.slopeHom_X0 K s).trans (by simp)
    · exact (RamanujanPetersson.FibBoundB.slopeHom_X1 K s).trans (by simp)
