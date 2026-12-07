-- Prove2me | Theorems.hex_3e.hex_50.Thm_GlobalTheory_Mem_SRe_isRedHom_conj
-- name    : GlobalTheory.Mem.SRe.isRedHom_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:29:53.015959+00:00
-- url     : https://prove2.me/theorems/3e5061f7-84fc-59ea-bc2a-2b2532aa593a
-- title:
--   SRe: is Red Hom conj
-- statement:
--   The SRe construction uses the is Red Hom conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAdelicPointCarriesRowLevel.lean#L111-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAdelicPointCarriesRowLevel.lean#L111-L124

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Definitions.hex_c1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjLevelConjCharacterSymmetricLevelStatement
import Definitions.hex_15.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFixedBasisReductionMapConjStatement
import Definitions.hex_46.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdelicPointCarriesRowLevel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe

theorem GlobalTheory.Mem.SRe.isRedHom_conj {D : D7} {X : HidaSetting D} {red : X.B.I.Gf → G0g D.nd}
    {b' : (Σ k : Fin 2, D.nd.PlG k) → Fin D.R.r → Fin X.B.I.n → X.B.I.E} (c : G0g D.nd) (hred : IsRedHom X red)
    (hf : FixRed X (fun k => c⁻¹ * red k * c) b') : IsRedHom X (fun k => c⁻¹ * red k * c) := by sorry
