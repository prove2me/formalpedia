-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.X_later_harmonic_not_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:56.590221+00:00
-- url     : https://prove2.me/submissions/831a82c9-62e4-491d-a1d1-0871f2dcf3ba

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution {n : ℕ} (τ : E →+* ℂ) (i i' : Fin (Dw.mult τ)) (h : i' < i) (b : Fin n) :
    IsHarmonic c (MvPolynomial.X ⟨τ, i, b⟩ : MvPolynomial (LtN Dw n) c.F) ∧
      (MvPolynomial.X ⟨τ, i, b⟩ : MvPolynomial (LtN Dw n) c.F) ∉
        Submodule.span c.F {P' : MvPolynomial (LtN Dw n) c.F | IsTopHarmonic c P'} := by
  classical
  constructor
  · intro σ j j'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  · intro hP
    have := LinearMap.eqOn_span (f := (rowShift Dw.mult n c.F τ i i' 1).toLinearMap) (g := LinearMap.id)
      (fun P' hP' => hP'.2.1 τ i i' h 1) hP
    simp only [rowShift, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, LinearMap.id_apply] at this
    rw [if_pos ⟨b, rfl⟩] at this
    simp at this
end GlobalTheory.NabUniqCompare
