-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2.sum_abs_gapS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:41.74577+00:00
-- url     : https://prove2.me/submissions/64670796-9186-4487-9136-7612f1e52bec

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
import Theorems.hex_50.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_sum_shift_le
import Theorems.hex_1b.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_abs_gap_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2
theorem _root_.solution (lam : Wt Ψ N) (u : ℝ) :
    ∑ o, |PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) u o| ≤ 2 * l1 lam + |u| := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h1 : ∀ τ : Ψ, ∑ i : Fin N, |PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) u (some (τ, i))| ≤
      2 * ∑ i, |lam τ i| := by
    intro τ
    calc ∑ i : Fin N, |PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) u (some (τ, i))|
        ≤ ∑ i : Fin N, (|lam τ i| + (if h : (i : ℕ) + 1 < N then |lam τ ⟨(i : ℕ) + 1, h⟩| else 0)) :=
          Finset.sum_le_sum fun i _ => abs_gap_le lam τ i
      _ ≤ 2 * ∑ i, |lam τ i| := by
          rw [Finset.sum_add_distrib]
          linarith [sum_shift_le (lam τ)]
  have h2 := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Ψ)) => h1 τ
  rw [← Finset.mul_sum] at h2
  have h3 : PB.gapS (fun x : Ψ × Fin N => lam x.1 x.2) u none = u := rfl
  rw [h3]
  unfold l1
  linarith
end GlobalTheory.CompanionTheory.Ar.Top.ConvergenceI2
