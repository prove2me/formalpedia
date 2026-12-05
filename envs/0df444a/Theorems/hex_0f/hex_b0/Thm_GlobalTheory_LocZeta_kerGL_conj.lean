-- Prove2me | Theorems.hex_0f.hex_b0.Thm_GlobalTheory_LocZeta_kerGL_conj
-- name    : GlobalTheory.LocZeta.kerGL_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:50:52.974296+00:00
-- url     : https://prove2.me/theorems/0fb0a998-3f3d-5b95-9129-8563c4cceee4
-- title:
--   Loc Zeta: ker GL conj
-- statement:
--   The Loc Zeta construction uses the ker GL conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumLocalSphericalZetaUnramified.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumLocalSphericalZetaUnramified.lean#L52-L62

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosetsStatement
import Definitions.hex_fb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumUnramifiedZetaSumUnitaryInertStatement
import Definitions.hex_0a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumQuotientTransportStatement
import Definitions.hex_57.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalZetaKernelGLRightInvariantIntegralStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedQuadraticCharSignSplitEqOneInertEqNegStatement
import Definitions.hex_60.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjLocalTwistedLFactorRatioSplitEqZetaSumStatement
import Definitions.hex_c5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjLocalTwistedLFactorRatioInertEqZetaSumStatement
import Definitions.hex_67.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisableStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisaStatement
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_8f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumLocalSphericalZetaUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocZeta

theorem GlobalTheory.LocZeta.kerGL_conj {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {r N : ℕ} {z : ℂˣ}
    {φ : GL (Fin r) (w.adicCompletion E) → ℂ} (hφ : KerGL w N z φ) :
    KerGL w N (star z) (fun g => starRingEnd ℂ (φ g)) := by sorry
