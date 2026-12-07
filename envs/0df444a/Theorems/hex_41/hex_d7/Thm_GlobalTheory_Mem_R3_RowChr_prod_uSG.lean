-- Prove2me | Theorems.hex_41.hex_d7.Thm_GlobalTheory_Mem_R3_RowChr_prod_uSG
-- name    : GlobalTheory.Mem.R3.RowChr.prod_uSG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:43.291086+00:00
-- url     : https://prove2.me/theorems/41d71320-0083-559b-b76d-7222c5b28e3a
-- title:
--   Row Chr: prod u SG
-- statement:
--   The Row Chr construction uses the prod u SG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L164-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L164-L179

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_Col_prod_uSG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr

theorem GlobalTheory.Mem.R3.RowChr.prod_uSG {E : Type} [Field E] [NumberField E] {M : Type} [CommMonoid M] {A B : Finset (HeightOneSpectrum (𝓞 E))}
    (hd : ∀ P ∈ B, P ∉ A) (f : Formalism.L2.Col.uSG A B → M) (a b : HeightOneSpectrum (𝓞 E) → M)
    (ha : ∀ w : Formalism.L2.Col.uSG A B, w.1 ∈ A → f w = a w.1) (hb : ∀ w : Formalism.L2.Col.uSG A B, w.1 ∉ A → w.1 ∈ B → f w = b w.1) :
    ∏ w, f w = (∏ w ∈ A, a w) * ∏ w ∈ B, b w := by sorry
