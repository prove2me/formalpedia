-- Prove2me | Theorems.hex_1d.hex_ee.Thm_GlobalTheory_FinZeta_SplitNorm_natCast_mem_of_dvd_absNorm
-- name    : GlobalTheory.FinZeta.SplitNorm.natCast_mem_of_dvd_absNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:54:48.291807+00:00
-- url     : https://prove2.me/theorems/1deefb00-0702-5602-bc0e-3b1400b4d815
-- title:
--   Split Norm: nat Cast mem of dvd abs Norm
-- statement:
--   The Split Norm construction uses the nat Cast mem of dvd abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceEigenvalueIsSqrtNorm.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceEigenvalueIsSqrtNorm.lean#L23-L31

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
import Definitions.hex_0d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_Hilbert90FiniteIdelesCongruence
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_d8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_f6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceEigenvalueIsSqrtNorm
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
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.SplitNorm

theorem GlobalTheory.FinZeta.SplitNorm.natCast_mem_of_dvd_absNorm {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ Ideal.absNorm w.asIdeal) : (q : 𝓞 K) ∈ w.asIdeal := by sorry
