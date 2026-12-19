-- Prove2me | Theorems.hex_11.hex_69.Thm_UpperTheory_Esk_MonomialSupportLemmas_fin_supp
-- name    : UpperTheory.Esk.MonomialSupportLemmas.fin_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:33:20.90361+00:00
-- url     : https://prove2.me/theorems/1169e909-7dbc-51c8-b66e-a2aa6fd3dfd1
-- title:
--   Monomial Support Lemmas: fin supp
-- statement:
--   The Monomial Support Lemmas construction uses the fin supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMonoP.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/AMonoP.lean#L18-L31

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Mathlib.NumberTheory.NumberField.ProductFormula
import Definitions.hex_d2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMonoP
import Theorems.hex_73.hex_b5.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_fin_supp
import Theorems.hex_68.hex_55.Thm_Formalism_FourierDecayAlt_P_HessianScalingIntegrals_fin_supp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MonomialSupportLemmas
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.MonomialSupportLemmas.fin_supp (y : (Af F)ˣ) : (Function.mulSupport fun w : Pl F => ‖pLoc F w (y : Af F)‖).Finite := by sorry
