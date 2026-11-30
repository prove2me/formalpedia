-- Prove2me | Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
-- name    : GroundTheory.LocalField.galoisEquivResidue_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:41:13.112923+00:00
-- url     : https://prove2.me/theorems/210907b1-445a-4bc2-bea0-4acc5ba0e185
-- title:
--   Local Field: galois Equiv Residue apply
-- statement:
--   The Local Field construction uses the galois Equiv Residue apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedGalois.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedGalois.lean#L175-L177

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial IntermediateField
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (K L)

theorem GroundTheory.LocalField.galoisEquivResidue_apply (h : ramificationIndex K L = 1) (σ : L ≃ₐ[K] L) :
    galoisEquivResidue K L h σ = residueAlgEquiv K L σ := by sorry

attribute [defeq] GroundTheory.LocalField.galoisEquivResidue_apply
