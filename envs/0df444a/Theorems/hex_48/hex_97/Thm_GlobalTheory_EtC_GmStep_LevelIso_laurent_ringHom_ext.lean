-- Prove2me | Theorems.hex_48.hex_97.Thm_GlobalTheory_EtC_GmStep_LevelIso_laurent_ringHom_ext
-- name    : GlobalTheory.EtC.GmStep.LevelIso.laurent_ringHom_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:43.500801+00:00
-- url     : https://prove2.me/theorems/4897af1c-4559-520f-98ac-4c453ddc1e4e
-- title:
--   Level Iso: laurent ring Hom ext
-- statement:
--   The Level Iso construction uses the laurent ring Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelSpecTensorPower.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelSpecTensorPower.lean#L19-L35

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
import Definitions.hex_7c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNerveLevelSpecTensorPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.LevelIso

theorem GlobalTheory.EtC.GmStep.LevelIso.laurent_ringHom_ext {B R : Type} [CommRing B] [CommRing R] {φ ψ : LaurentPolynomial B →+* R}
    (hC : φ.comp LaurentPolynomial.C = ψ.comp LaurentPolynomial.C)
    (hT : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) : φ = ψ := by sorry
