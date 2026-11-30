-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:56:18.138817+00:00
-- url     : https://prove2.me/submissions/a8cc3377-d095-4449-bf7f-64d237a4091f

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_c1.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_fund_pow
import Theorems.hex_0d.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_xId_iff
import Theorems.hex_55.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_dId_forward
import Theorems.hex_e4.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_dId_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution : ∀ {o C : Type} [CommRing o] [Field C] [Algebra o C] [IsAlgClosed C] [CharZero C] (RC : Subalgebra o C) (v : Valuation C NNReal), (∀ c, c ∈ RC ↔ v c ≤ 1) → ∀ (p : ℕ) [Fact p.Prime], v (p : C) < 1 → ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F p] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s) (w : C) (χ : Sg → F → C) (φ : Equiv.Perm Sg), D.Base RC p w → ∀ AA : HopfOrder (C := C) RC (Fin n → F), AA.carrier.toAddSubgroup = D.M → FStable F AA.carrier → ∀ (σ : MulChar F RC), IsFund p σ → FlagConcl v p AA.carrier (Pi.basisFun F (Fin n)) σ → ∀ e : Sg → ℕ, (∀ τ a, χ τ a = ((σ ^ p ^ e τ) a : RC)) → (∀ τ, σ ^ p ^ e (φ τ) = σ ^ p ^ (e τ + 1)) → (∀ τ, (∀ g ∈ sqIdeal (augIdeal AA.carrier), (g, 0) ∈ D.Th τ) ∧ (∀ (a : F) g m, (g, m) ∈ D.Th τ → ((fun x => g (a • x)), χ τ a • m) ∈ D.Th τ) ∧ ∀ g ∈ eig AA.carrier (σ ^ p ^ e τ), (g, 0) ∈ D.Th τ → g ∈ sqIdeal (augIdeal AA.carrier)) → ∀ τ i, D.dId RC p (χ τ) i = D.xId (χ τ) i := by
  intro o C _ _ _ _ _ RC v _ p _ _ F _ _ _ _ n Sg r s D w χ φ hB AA hM _ σ hσ hF e hχ _ _ τ i
  obtain ⟨c, δ, h, -, -⟩ := hF
  obtain ⟨-, -, hX, hD, -, -⟩ := h i (e τ)
  have hint := hB.M_le
  ext y
  constructor
  · intro hy
    obtain ⟨c', hc', rfl⟩ := PtDx.dId_forward RC D AA.carrier hM hint p _
      (PtDx.fund_pow RC p σ hσ (e τ)) (χ τ) (hχ τ) i y hy
    rw [hD, ← hX] at hc'
    exact (PtDx.xId_iff RC D AA.carrier hM hint _ (χ τ) (hχ τ) i _).2 ⟨c', hc', rfl⟩
  · intro hy
    obtain ⟨c', hc', rfl⟩ := (PtDx.xId_iff RC D AA.carrier hM hint _ (χ τ) (hχ τ) i y).1 hy
    rw [hX, ← hD] at hc'
    exact PtDx.dId_backward RC D AA.carrier hM p _ (χ τ) (hχ τ) i c' hc'
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
