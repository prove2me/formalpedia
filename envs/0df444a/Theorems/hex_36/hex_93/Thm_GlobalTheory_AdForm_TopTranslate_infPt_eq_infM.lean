-- Prove2me | Theorems.hex_36.hex_93.Thm_GlobalTheory_AdForm_TopTranslate_infPt_eq_infM
-- name    : GlobalTheory.AdForm.TopTranslate.infPt_eq_infM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:49:32.004728+00:00
-- url     : https://prove2.me/theorems/36937182-e7c2-5ee7-89f9-3deff349c199
-- title:
--   Top Translate: inf Pt eq inf M
-- statement:
--   The Top Translate construction uses the inf Pt eq inf M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FormTranslateRealPointReadByPeriod.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FormTranslateRealPointReadByPeriod.lean#L21-L24

import Mathlib
import Definitions.hex_b2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrcSingleApply
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SurjectiveTopMap
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormTranslateRealPointReadByPeriod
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TopTranslate
open GlobalTheory.Mem.ColAd GlobalTheory.Core.Rk.TopLift

theorem GlobalTheory.AdForm.TopTranslate.infPt_eq_infM {D : D7} (θ : InfFam D) (x : GA D D.sp.X') (τ : D.what₂.Tau) :
    ((infPt θ x τ : GL _ ℂ) : Matrix _ _ ℂ) = infM θ D.sp.X' (rankP D) x τ := by sorry
