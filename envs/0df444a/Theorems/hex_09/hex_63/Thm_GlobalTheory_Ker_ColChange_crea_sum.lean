-- Prove2me | Theorems.hex_09.hex_63.Thm_GlobalTheory_Ker_ColChange_crea_sum
-- name    : GlobalTheory.Ker.ColChange.crea_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:13:06.747176+00:00
-- url     : https://prove2.me/theorems/09639518-7143-53ca-9562-2a81c1918180
-- title:
--   Col Change: crea sum
-- statement:
--   The Col Change construction uses the crea sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealSmulSplit.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealSmulSplit.lean#L84-L100

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLawsStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ColChange
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.Ker.ColChange.crea_sum (C : Ctx S T) {f : WO S T → ℂ} (hf : C.IsTh f) (τ : D.what₂.Tau)
    (s : Matrix (Fin T.rank) (Fin T.rank) ℂ) {ι : Type} (t : Finset ι) (z : ι → Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    crea (heisO C.ψ S T) C.θ τ (cplxO 1 s) (∑ l ∈ t, z l) f =
      ∑ l ∈ t, crea (heisO C.ψ S T) C.θ τ (cplxO 1 s) (z l) f := by sorry
