-- Prove2me | Theorems.hex_1d.hex_87.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_smul_mem
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:31:18.856916+00:00
-- url     : https://prove2.me/theorems/1d877a57-50ad-51d3-8af7-9424b24bce50
-- title:
--   Lattice Normal Form Unipotent: exists smul mem
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L39-L44

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]
omit [IsDiscreteValuationRing O]

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_smul_mem (Λ : Submodule O Y) [h : Submodule.IsLattice F Λ] (y : Y) :
    ∃ s : O, s ≠ 0 ∧ s • y ∈ Λ := by sorry
