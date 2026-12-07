-- Prove2me | Theorems.hex_24.hex_f7.Thm_GlobalTheory_AdTh_IoExtPf_minor_ne
-- name    : GlobalTheory.AdTh.IoExtPf.minor_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:01.450126+00:00
-- url     : https://prove2.me/theorems/24f77fb6-be92-5089-94d3-63f2f884103a
-- title:
--   Io Ext Pf: minor ne
-- statement:
--   The Io Ext Pf construction uses the minor ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionOfLowSmoothLines.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionOfLowSmoothLines.lean#L66-L81

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_55.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorTorusActionStatement
import Definitions.hex_79.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuumStatement
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorNeZeroStatement
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfLowSmoothLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.IoExtPf
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.AdTh.IoExtPf.minor_ne (τ : D.what₂.Tau) (a b k : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ n) :
    (Matrix.of fun α β : Fin k => (varF τ (a + β) (b + α) : MvPolynomial (FVar D m n) ℂ)).det ≠ 0 := by sorry
