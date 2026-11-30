-- Prove2me | Theorems.hex_1b.hex_e2.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_exists_X_pow_smul_mem_range
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.exists_X_pow_smul_mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:05:13.643056+00:00
-- url     : https://prove2.me/theorems/1be2eb6b-da4f-4dcc-a7cf-0da3900a8036
-- title:
--   Tower Ax: exists X pow smul mem range
-- statement:
--   The Tower Ax construction uses the exists X pow smul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformCokernel.lean#L90-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformCokernel.lean#L90-L122

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_05.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernel
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} {ρ : Fin g → R}
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
  {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S}
  {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
open GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
variable (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S)
  fun j t => mm j e t S)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.exists_X_pow_smul_mem_range (H : TowerAx ρ res p mm)
    (hyp : ∀ e S j t (b : T e t (insert j S)), S.Nonempty → ∃ (k : ℕ) (t' : ℤ) (a : T e t' S),
      GrSum.of (hc e (insert j S)) t' (res e t' S (insert j S) (Finset.subset_insert j S) a) =
        (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc e (insert j S)) t b)
    (S : Finset ι) (j : ι) (hS : S.Nonempty) (e : ℕ) (t : ℤ) (w : T (e + 1) t (insert j S))
    (hw : w ∈ Ideal.span (Set.range ρ) ^ (e + 1) • (⊤ : Submodule R (T (e + 1) t (insert j S)))) :
    ∃ (h : w ∈ Ks p e t (insert j S)) (k : ℕ),
      (MvPolynomial.X j : MvPolynomial ι (MvPolynomial (Fin g) R)) ^ k •
          (H.ops hc (insert j S)).of e t ⟨w, h⟩ ∈
        LinearMap.range (H.resTot hc S (insert j S) (Finset.subset_insert j S)) := by sorry
