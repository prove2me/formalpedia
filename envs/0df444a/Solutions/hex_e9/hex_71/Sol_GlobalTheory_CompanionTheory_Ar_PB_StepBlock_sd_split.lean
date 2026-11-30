-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.sd_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:04:23.174813+00:00
-- url     : https://prove2.me/submissions/6d741553-5448-4560-b540-951b855dd500

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
theorem _root_.solution (T : Matrix (Fin N) (Fin N) ℂ) (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (hz : ∀ a b, P a → P b → ¬ Q a → Q b → T a b = 0) :
    sd T P = sd T (fun a => P a ∧ Q a) * sd T (fun a => P a ∧ ¬ Q a) := by
  have key := Matrix.twoBlockTriangular_det (sq T P) (fun x => Q x.1) (fun x hx y hy => hz _ _ x.2 y.2 hx hy)
  unfold sd
  rw [key]
  congr 1
  · rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeSubtypeEquivSubtypeInter P Q).symm]
    rfl
  · rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeSubtypeEquivSubtypeInter P (fun a => ¬ Q a)).symm]
    rfl
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
