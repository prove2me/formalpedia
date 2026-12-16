-- Prove2me | Theorems.hex_00.hex_32.Thm_GlobalTheory_FPair_bil
-- name    : GlobalTheory.FPair.bil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:05.481367+00:00
-- url     : https://prove2.me/theorems/003228dd-265e-53aa-a68e-09e22533fe86
-- title:
--   FPair: bil
-- statement:
--   The FPair construction uses the bil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfinitePairBounds.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfinitePairBounds.lean#L27-L30

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Definitions.hex_bb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingExtendScalarsStatement
import Definitions.hex_ba.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemVertexLatticeOrthonormalCoordsTopNodeIff
import Definitions.hex_02.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeVertexLatticeGridCorner
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingIntegralUpToExponentsStatement
import Definitions.hex_fc.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceValuationLocalDegreeArithmeticStatement
import Definitions.hex_38.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotalExponentTopWeightBound
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNormStatement
import Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanBranchingConstantBoundStatement
import Definitions.hex_f4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePairBounds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FPair

theorem GlobalTheory.FPair.bil {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W →ₗ[K] K) (s s' : K) (u : V) (v : W) : f (s • u) (s' • v) = s * (s' * f u v) := by sorry
