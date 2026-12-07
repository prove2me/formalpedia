-- Prove2me | Theorems.hex_1e.hex_5d.Thm_PositivityTheory_ThKW_fderiv_vacF
-- name    : PositivityTheory.ThKW.fderiv_vacF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:28:40.498088+00:00
-- url     : https://prove2.me/theorems/1e5d60d3-6b75-5047-a089-954149efde8c
-- title:
--   Th KW: fderiv vac F
-- statement:
--   The Th KW construction uses the fderiv vac F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutRealA.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutRealA.lean#L49-L64

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCMStatement
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariantStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharHalfSymplecticFormRealCoordinatesStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeisenbergOperatorBoundedThetaFunctionStatement
import Definitions.hex_75.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormRealCoordinateMatrixHermitianDetNeZStatement
import Definitions.hex_09.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCoordinateActionUnitaryPreservesHermitianForStatement
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinatesStatement
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHomActionRealCoordinatesEqStatement
import Definitions.hex_ea.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHomsStatement
import Definitions.hex_e2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicAddRealChartPointStatement
import Definitions.hex_ad.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalvedSymplecticFormFiniteRealOrthogonalStatement
import Definitions.hex_de.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionSmoothVectorRealHeisenbergStatement
import Definitions.hex_38.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOfSmoothRealHeisenbergLevelStatement
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedModelThetaFunctionBoundedStatement
import Definitions.hex_00.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfHeisenbergInvariantNormsStatement
import Definitions.hex_eb.hex_2b.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutRealA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF GlobalTheory.RealWeil
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
  {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKW.fderiv_vacF (hc : IsCharAF F ψ) (ι : (InfinitePlace F → ℂ) →+ AEF F E) (s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ)
    (G : BBF σ JS JT ξ₀ ψ) (hG : Sm (rhoVF σ JS JT ξ₀ ψ hc ι) G) (hv : IsVacF σ JS JT ξ₀ ψ ι s G.1)
    (z : IxF F nS nT → ℂ) :
    fderiv ℝ (fun v => rhoVF σ JS JT ξ₀ ψ hc ι v G) 0 z +
      Complex.I • fderiv ℝ (fun v => rhoVF σ JS JT ξ₀ ψ hc ι v G) 0 (Complex.I • s *ᵥ z) = 0 := by sorry
