-- Prove2me | Theorems.hex_0b.hex_6e.Thm_GlobalTheory_IdeleRestr_exists_idele_comp
-- name    : GlobalTheory.IdeleRestr.exists_idele_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:44.609651+00:00
-- url     : https://prove2.me/theorems/0b6ec97b-c143-56cd-b797-03b6ecd87539
-- title:
--   Idele Restr: exists idele comp
-- statement:
--   The Idele Restr construction uses the exists idele comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleRestrictedProductStructure.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleRestrictedProductStructure.lean#L72-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_e7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ConeSoB GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IdeleRestr.exists_idele_comp (a : (AE F E)ˣ) (c : ∀ v : Pl F, (Fv F v ⊗[F] E)ˣ)
    (hc : ∀ᶠ v in cofinite, ((c v : Fv F v ⊗[F] E) ∈ intLoc F E v ∧ (((c v)⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ intLoc F E v)) :
    ∃ x : (AE F E)ˣ, (∀ w, GlobalTheory.Doubling.unitInf F E w x = GlobalTheory.Doubling.unitInf F E w a) ∧
      ∀ v, GlobalTheory.Doubling.unitFin F E v x = c v := by sorry
