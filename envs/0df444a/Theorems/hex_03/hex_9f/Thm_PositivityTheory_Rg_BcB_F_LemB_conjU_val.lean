-- Prove2me | Theorems.hex_03.hex_9f.Thm_PositivityTheory_Rg_BcB_F_LemB_conjU_val
-- name    : PositivityTheory.Rg.BcB.F.LemB.conjU_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:25:12.918007+00:00
-- url     : https://prove2.me/theorems/039fd9f0-52f7-55d1-b8b0-8a1b0dd40f82
-- title:
--   Lem B: conj U val
-- statement:
--   The Lem B construction uses the conj U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/IrredCompSurj.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/IrredCompSurj.lean#L61-L63

import Definitions.hex_b8.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_BcWeyl
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_f0.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_IrredCompSurj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemB
variable {L : Type} [Field L] (s : L →+* L) {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.LemB.conjU_val (b : GL (Fin n) L) (hb : cT s b.val * b.val = antiJ L n) (H : Subgroup (GL (Fin n) L))
    (hH : ∀ g, g ∈ H ↔ g ∈ UJ s (1 : Matrix (Fin n) (Fin n) L)) (x : H) :
    ((conjU s b hb H hH x : GU s n) : GL (Fin n) L) = b⁻¹ * x.1 * b := by sorry
