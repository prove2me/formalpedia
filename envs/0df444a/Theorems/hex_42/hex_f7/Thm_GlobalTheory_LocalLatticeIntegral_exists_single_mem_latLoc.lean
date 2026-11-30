-- Prove2me | Theorems.hex_42.hex_f7.Thm_GlobalTheory_LocalLatticeIntegral_exists_single_mem_latLoc
-- name    : GlobalTheory.LocalLatticeIntegral.exists_single_mem_latLoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:13.121151+00:00
-- url     : https://prove2.me/theorems/42f7c403-b79a-59cc-9fc0-8b30f9d5b33b
-- title:
--   Local Lattice Integral: exists single mem lat Loc
-- statement:
--   The Local Lattice Integral construction uses the exists single mem lat Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingleMemLatLoc.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingleMemLatLoc.lean#L42-L59

import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_aa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLatLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalLatticeIntegral
open NumberField

theorem GlobalTheory.LocalLatticeIntegral.exists_single_mem_latLoc : ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [NumberField E] [inst_4 : Algebra F E] {n : ℕ} (L : Submodule (NumberField.RingOfIntegers E) (Fin n → E)) [Submodule.IsLattice E L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)), ∃ (c : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v), c ≠ (0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ∧ ∀ (i : Fin n), Pi.single i (c ⊗ₜ[F] (1 : E)) ∈ GlobalTheory.AdelicU.latLoc F L v := by sorry
