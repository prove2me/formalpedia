-- Prove2me | Theorems.hex_24.hex_f0.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_bdd
-- name    : GlobalTheory.CompanionTheory.Ipf.Aut.Adj.clause_bdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:51:15.34474+00:00
-- url     : https://prove2.me/theorems/24f0ebf6-718c-5ce3-962b-811a8d054059
-- title:
--   Adj: clause bdd
-- statement:
--   The Adj construction uses the clause bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaIntertwinerAdjointIsRealThetaIntertwine.lean#L552-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaIntertwinerAdjointIsRealThetaIntertwine.lean#L552-L598

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ipf GlobalTheory.CompanionTheory.Ipf.Aut GlobalTheory.CompanionTheory.Ipf.Aut.Adj
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {M' : DSModel W S'} {Z P : Type}
  [AddCommGroup P] [Module ℂ P] {θ : InfFam D} {ω : GA D V × GA D W →* Module.End ℂ (Z → ℂ)}
  {ω' : GA D W × GA D V →* Module.End ℂ (Z → ℂ)} {pt : P → Z → ℂ} {It : P →ₗ[ℂ] SmT M →ₗ[ℂ] SmT M'}
  {Tp : P → SmT M' →ₗ[ℂ] SmT M}

theorem GlobalTheory.CompanionTheory.Ipf.Aut.Adj.clause_bdd (hI : GlobalTheory.Grid.IsIntw θ M' M ω' pt It) (hA : AdjRel It Tp) (φ : P) (w : ∀ τ, M.H τ) :
    ∃ c : ℝ, ∀ v : M'.Vec, ‖ellT M w (inclT M (Tp φ (PiTensorProduct.tprod ℂ v)))‖ ≤ c * ∏ τ, ‖(v τ : M'.H τ)‖ := by sorry
