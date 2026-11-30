-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.strictMono_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:57.345206+00:00
-- url     : https://prove2.me/submissions/d4ee888f-8445-4ea8-9a34-dcfcc1b6a64d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
theorem _root_.solution {k m : ℕ} (e : Fin k → Fin N) (c : Fin m → Fin N) (he : StrictMono e)
    (hc : StrictMono c) (hec : ∀ x y, e x < c y) :
    StrictMono (Sum.elim e c ∘ finSumFinEquiv.symm) := by
  intro x y hxy
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      simp only [Function.comp, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      exact he (Fin.lt_def.2 (by simpa only [Fin.lt_def, Fin.val_castAdd] using hxy))
    | right y =>
      simp only [Function.comp, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inl, Sum.elim_inr]
      exact hec x y
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      exfalso
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
      have := y.2
      omega
    | right y =>
      simp only [Function.comp, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      exact hc (Fin.lt_def.2 (by
        have h' := Fin.lt_def.1 hxy
        simp only [Fin.val_natAdd] at h'
        omega))
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
