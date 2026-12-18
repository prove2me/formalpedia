-- Prove2me | Theorems.hex_30.hex_3e.Thm_GlobalTheory_DetHT_log_w_valAt_inv
-- name    : GlobalTheory.DetHT.log_w_valAt_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:58:46.296692+00:00
-- url     : https://prove2.me/theorems/303eb89b-c91f-5a84-8ff4-24223a5200cb
-- title:
--   Det HT: log w val At inv
-- statement:
--   The Det HT construction uses the log w val At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefIndicators.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicNormNefIndicators.lean#L91-L94

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_d3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatementStatement
import Definitions.hex_c9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometricStatement
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringPrintsAnyLevelStatement
import Definitions.hex_f7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatementStatement
import Definitions.hex_5f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatementStatement
import Definitions.hex_31.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatementStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatementStatement
import Definitions.hex_d4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatementStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypothesesStatement
import Definitions.hex_64.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHoldsStatement
import Definitions.hex_94.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicators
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.DetHT

theorem GlobalTheory.DetHT.log_w_valAt_inv {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (e : Ext v)
    (y : AlgPt Y) {g : Y.Fn} (h : GlobalTheory.Cartier.UnitAt (below y.1) g) :
    Real.log (e.w (valAt y.1 g⁻¹)) = -Real.log (e.w (valAt y.1 g)) := by sorry
