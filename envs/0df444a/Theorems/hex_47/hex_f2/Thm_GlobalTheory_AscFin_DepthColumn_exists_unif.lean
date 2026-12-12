-- Prove2me | Theorems.hex_47.hex_f2.Thm_GlobalTheory_AscFin_DepthColumn_exists_unif
-- name    : GlobalTheory.AscFin.DepthColumn.exists_unif
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:38.624727+00:00
-- url     : https://prove2.me/theorems/47f2218c-3828-59ac-92d9-d9ede67b78c0
-- title:
--   Depth Column: exists unif
-- statement:
--   The Depth Column construction uses the exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitFrameOddLatticeLeft.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitFrameOddLatticeLeft.lean#L56-L63

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletion
import Definitions.hex_cf.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualModulusShiftHalfMemCompletedModulusHom
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameOddLatticeLeft
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_HeckeParts_exists_unif
import Theorems.hex_d3.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__Tame_exists_unif_24bb7d189213
import Theorems.hex_d1.hex_24.Thm_PI_SplitIntLoc_Proof_exists_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DepthColumn
open GlobalTheory.FinPl (SplitPt Frame latMul)
open GlobalTheory.FinPl.FrameLat
open scoped Pointwise
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.AscFin.DepthColumn.exists_unif (p : SplitPt D k) {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : Formalism.L2.NTheta.IsIdemAt p.e w)
    {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) :
    ∃ t ∈ w.asIdeal, valuation k (p.pr (incA D (t : D.host.E))) = valuation k (ϖ : k) := by sorry
