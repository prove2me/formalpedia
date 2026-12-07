-- Prove2me | Theorems.hex_20.hex_f8.Thm_GlobalTheory_RealMove_lip_list
-- name    : GlobalTheory.RealMove.lip_list
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:11:55.276154+00:00
-- url     : https://prove2.me/theorems/20f8713b-02ad-5389-b1e4-3d991b51c6cf
-- title:
--   Real Move: lip list
-- statement:
--   The Real Move construction uses the lip list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LipschitzBoundRealUnipotentAction.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LipschitzBoundRealUnipotentAction.lean#L32-L50

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_6e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdMapMulSingleApply
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LipschitzBoundRealUnipotentAction
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.RealMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Eqv
variable {D : D7}

theorem GlobalTheory.RealMove.lip_list {ι : Type*} (θ : InfFam D) {V : HSp D} (A : Fr V) (φ : GA D V → ℂ) (c : ℝ) (hL : Lip θ A φ c)
    (τf : ι → D.what₂.Tau) (Xf Yf : ι → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hX : ∀ i, Xf i ∈ lieAt V (τf i)) (hY : ∀ i, Yf i ∈ lieAt V (τf i)) (l : List ι) (y : GA D V) :
    ‖φ (y * (l.map fun i => oneP θ V (τf i) (Xf i) 1 * oneP θ V (τf i) (Yf i) 1).prod) - φ y‖ ≤
      c * (l.map fun i => hsn (A.fr (τf i) * Xf i * (A.fr (τf i))⁻¹) +
        hsn (A.fr (τf i) * Yf i * (A.fr (τf i))⁻¹)).sum := by sorry
