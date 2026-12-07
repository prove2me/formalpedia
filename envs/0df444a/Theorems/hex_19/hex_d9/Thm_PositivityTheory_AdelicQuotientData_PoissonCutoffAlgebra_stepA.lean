-- Prove2me | Theorems.hex_19.hex_d9.Thm_PositivityTheory_AdelicQuotientData_PoissonCutoffAlgebra_stepA
-- name    : PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra.stepA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:30:28.822367+00:00
-- url     : https://prove2.me/theorems/19d96e98-62ab-58d6-8d1c-f1a6ccf00f54
-- title:
--   Poisson Cutoff Algebra: step A
-- statement:
--   The Poisson Cutoff Algebra construction uses the step A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PoissonCutoffAlgebra.lean#L135-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PoissonCutoffAlgebra.lean#L135-L147

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_80.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualOfCovolumeOne
import Definitions.hex_73.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PoissonCutoffAlgebra
import Theorems.hex_dd.hex_d2.Thm_Formalism_DivisionValues_stepA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra.stepA (hD : D0) (hM : AdelicLinearChange) (ψ : AddChar (Ad E) ℂ) (η : (Fin k → Ad E) → ℝ) (s : (Fin k → Ad E) → GA E k)
    (φ : XB E k) (g : GA E k) (ξ : Fin k → E) :
    ∫ x, Ps η s φ g (x ᵥ* g.val) * B ψ x (fun i => algebraMap E (Ad E) (ξ i)) ∂vecMeasure E (Fin k) =
      ((Dt g)⁻¹ : ℝ) • Jf ψ η s φ g ξ := by sorry
