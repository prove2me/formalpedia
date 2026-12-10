-- Prove2me | Theorems.hex_15.hex_d8.Thm_GlobalTheory_PDivGroup_finrank_generic_le_special_and_free
-- name    : GlobalTheory.PDivGroup.finrank_generic_le_special_and_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:22:12.304639+00:00
-- url     : https://prove2.me/theorems/15d809fc-54a2-5092-b34d-fea9816e2f10
-- title:
--   PDiv Group: finrank generic le special and free
-- statement:
--   The PDiv Group construction uses the finrank generic le special and free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L15-L32

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.finrank_generic_le_special_and_free {R M : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) ≤
        Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) ∧
      (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) ≤
        Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) → Module.Free R M) := by sorry
