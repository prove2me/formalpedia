-- Prove2me | Theorems.hex_16.hex_06.Thm_GlobalTheory_UnitDetRoot_exists_unit_detRoot
-- name    : GlobalTheory.UnitDetRoot.exists_unit_detRoot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:22.618476+00:00
-- url     : https://prove2.me/theorems/16060462-731e-5650-b9e9-9401a232b9ef
-- title:
--   Unit Det Root: exists unit det Root
-- statement:
--   The Unit Det Root construction uses the exists unit det Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDetRoot.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDetRoot.lean#L21-L42

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_84.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDetRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitDetRoot

theorem GlobalTheory.UnitDetRoot.exists_unit_detRoot : ∀ (D : D7) (V : HSp D) (N : ℕ), Odd N → ∀ k ∈ GfC V, (∀ z ∈ Formalism.L2.Pj.latHat V, ∃ y ∈ Formalism.L2.Pj.latHat V, (finHom V k).1.mulVec z - z = N • y) → ∃ x : (AE D)ˣ, FinUnit x ∧ IsDetRoot V k x ∧ ∃ y ∈ intAE D, finPart D (x : AE D) - 1 = N • y := by sorry
