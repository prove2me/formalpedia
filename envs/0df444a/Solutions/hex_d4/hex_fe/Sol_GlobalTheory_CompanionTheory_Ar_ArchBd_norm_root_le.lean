-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.norm_root_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:59:42.287335+00:00
-- url     : https://prove2.me/submissions/631fa82b-b964-404f-9c0b-cd0cee20e92b

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution (p : Polynomial ℂ) (hp : p.Monic) (W : ℂ) (hW : p.eval W = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i, ‖p.coeff i‖ ≤ B) : ‖W‖ ≤ 1 + B := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero hW
  have h2 : p.cauchyBound ≤ B.toNNReal + 1 := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun i _ => ?_) le_rfl
    exact NNReal.le_toNNReal_of_coe_le (hB i)
  have h3 : (‖W‖₊ : ℝ) ≤ ((B.toNNReal + 1 : NNReal) : ℝ) := by
    exact_mod_cast h1.le.trans h2
  simpa [add_comm, Real.coe_toNNReal _ hB0] using h3
end GlobalTheory.CompanionTheory.Ar.ArchBd
