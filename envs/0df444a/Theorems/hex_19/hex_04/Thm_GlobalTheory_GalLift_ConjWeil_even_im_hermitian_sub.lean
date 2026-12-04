-- Prove2me | Theorems.hex_19.hex_04.Thm_GlobalTheory_GalLift_ConjWeil_even_im_hermitian_sub
-- name    : GlobalTheory.GalLift.ConjWeil.even_im_hermitian_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:14.364687+00:00
-- url     : https://prove2.me/theorems/19046f42-a11b-5337-9102-5e7262db9dd8
-- title:
--   Conj Weil: even im hermitian sub
-- statement:
--   The Conj Weil construction uses the even im hermitian sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjWeil.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjWeil.lean#L34-L40

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_1d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjWeil
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift GlobalTheory.GalLift.ConjWeil

theorem GlobalTheory.GalLift.ConjWeil.even_im_hermitian_sub (R : Ranks) : 0 % 2 = R.nV % 2 ∧ (0 + 1) % 2 = R.r % 2 := by sorry
