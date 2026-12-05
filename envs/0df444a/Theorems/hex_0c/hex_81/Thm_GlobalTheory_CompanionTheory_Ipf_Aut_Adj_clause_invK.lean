-- Prove2me | Theorems.hex_0c.hex_81.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_clause_invK
-- name    : GlobalTheory.CompanionTheory.Ipf.Aut.Adj.clause_invK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:50:55.297371+00:00
-- url     : https://prove2.me/theorems/0c8144a2-636a-5abd-99d8-071ab3f7e378
-- title:
--   Adj: clause inv K
-- statement:
--   The Adj construction uses the clause inv K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaIntertwinerAdjointIsRealThetaIntertwine.lean#L634-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaIntertwinerAdjointIsRealThetaIntertwine.lean#L634-L651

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
variable [DecidableEq D.what₂.Tau]

theorem GlobalTheory.CompanionTheory.Ipf.Aut.Adj.clause_invK (hω : ∀ g h, ω' (h, g) = ω (g, h)) (hI : GlobalTheory.Grid.IsIntw θ M' M ω' pt It) (hA : AdjRel It Tp)
    (τ : D.what₂.Tau) (h : Matrix (Fin W.rank) (Fin W.rank) ℂ) (hh : h ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ)) (φ φ' : P)
    (v v' : SmT M') (hp : pt φ' = ω (1, atTau θ W τ h) (pt φ)) (hv : inclT M' v' = actT M' τ h (inclT M' v)) :
    Tp φ' v' = Tp φ v := by sorry
