-- Prove2me | Theorems.hex_26.hex_4d.Thm_GlobalTheory_MuInert_valuation_eq_uniformizer
-- name    : GlobalTheory.MuInert.valuation_eq_uniformizer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:39:47.96248+00:00
-- url     : https://prove2.me/theorems/264d929c-6f2c-5bc3-a327-aa1006d4988e
-- title:
--   Mu Inert: valuation eq uniformizer
-- statement:
--   The Mu Inert construction uses the valuation eq uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharCMEtaLocalEqNegOnePowValInert.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharCMEtaLocalEqNegOnePowValInert.lean#L16-L34

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleMemNsUnits
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferEqOfIsOpenKer
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInert
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.MuInert

theorem GlobalTheory.MuInert.valuation_eq_uniformizer {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    {x : w.adicCompletion E} (hx : Valued.v x = WithZero.exp (-1 : ℤ)) :
    ValuativeRel.valuation (w.adicCompletion E) x = ValuativeRel.uniformizer (w.adicCompletion E) := by sorry
