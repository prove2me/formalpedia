-- Prove2me | Theorems.hex_33.hex_d6.Thm_GlobalTheory_AdTh_PhaseMap_X_eq_varF
-- name    : GlobalTheory.AdTh.PhaseMap.X_eq_varF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:23:11.841121+00:00
-- url     : https://prove2.me/theorems/33d69539-065f-5cda-a6a5-01433d6da347
-- title:
--   Phase Map: X eq var F
-- statement:
--   The Phase Map construction uses the X eq var F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelExtensionFirst.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelExtensionFirst.lean#L184-L187

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_06.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSourceStatement
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasis
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfIntertwinesUpToScalar
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorFockVacuum
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorNeZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_77.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionFirst
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.PhaseMap
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {m n : ℕ} {l : Geo.Tor.Level H} (c : Coeff l)
variable {lt : LtN Dw n → FVar D m n}

theorem GlobalTheory.AdTh.PhaseMap.X_eq_varF (k : FVar D m n) {t : D.what₂.Tau} {i b : ℕ} (h1 : k.1 = t) (h2 : (k.2.1 : ℕ) = i) (h3 : (k.2.2 : ℕ) = b) :
    (MvPolynomial.X k : MvPolynomial (FVar D m n) ℂ) = varF t i b := by sorry
