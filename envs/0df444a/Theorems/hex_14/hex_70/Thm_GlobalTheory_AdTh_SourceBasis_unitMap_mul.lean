-- Prove2me | Theorems.hex_14.hex_70.Thm_GlobalTheory_AdTh_SourceBasis_unitMap_mul
-- name    : GlobalTheory.AdTh.SourceBasis.unitMap_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:36.507337+00:00
-- url     : https://prove2.me/theorems/147076cb-327e-573f-a3d5-59198c1372dc
-- title:
--   Source Basis: unit Map mul
-- statement:
--   The Source Basis construction uses the unit Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L238-L242

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SourceBasis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
local notation "dR" => Formalism.IndefR.Datum.dRho (heisO ψ S T) θ

theorem GlobalTheory.AdTh.SourceBasis.unitMap_mul {m n : ℕ} (H U : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (j : Fin n) :
    unitMap (H * U) B i j = ∑ l, U⁻¹ j l • unitMap H B i l := by sorry
