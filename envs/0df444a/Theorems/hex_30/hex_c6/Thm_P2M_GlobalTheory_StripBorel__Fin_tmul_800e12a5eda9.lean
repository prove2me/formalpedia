-- Prove2me | Theorems.hex_30.hex_c6.Thm_P2M_GlobalTheory_StripBorel__Fin_tmul_800e12a5eda9
-- name    : P2M_GlobalTheory_StripBorel__Fin_tmul_800e12a5eda9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:00:19.001087+00:00
-- url     : https://prove2.me/theorems/30c6cb70-ba0b-5d44-bbbc-ee7b84e66ebe
-- title:
--   P2 M Global Theory Strip Borel  Fin tmul 800e12a5eda9: P2 M Global Theory Strip Borel  Fin tmul 800e12a5eda9
-- statement:
--   The P2 M Global Theory Strip Borel  Fin tmul 800e12a5eda9 construction uses the P2 M Global Theory Strip Borel  Fin tmul 800e12a5eda9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L40-L41

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}

theorem P2M_GlobalTheory_StripBorel__Fin_tmul_800e12a5eda9 (b : Af D.host.F) (x : D.host.E) : ιFin D (b ⊗ₜ[D.host.F] x) = inrA D b ⊗ₜ[D.host.F] x := by sorry

alias «GlobalTheory».«StripBorel».«ιFin_tmul» := P2M_GlobalTheory_StripBorel__Fin_tmul_800e12a5eda9
