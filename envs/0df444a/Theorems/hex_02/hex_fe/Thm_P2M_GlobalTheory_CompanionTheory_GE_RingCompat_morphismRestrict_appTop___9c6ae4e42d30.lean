-- Prove2me | Theorems.hex_02.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_GE_RingCompat_morphismRestrict_appTop___9c6ae4e42d30
-- name    : P2M_GlobalTheory_CompanionTheory_GE_RingCompat_morphismRestrict_appTop___9c6ae4e42d30
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T21:01:25.340997+00:00
-- url     : https://prove2.me/theorems/02fe1031-ac77-5884-9e50-c54221cd1ecb
-- title:
--   P2 M Global Theory Companion Theory GE Ring Compat morphism Restrict app Top   9c6ae4e42d30: P2 M Global Theory Companion Theory GE Ring Compat morphism Restrict app Top   9c6ae4e42d30
-- statement:
--   The P2 M Global Theory Companion Theory GE Ring Compat morphism Restrict app Top   9c6ae4e42d30 construction uses the P2 M Global Theory Companion Theory GE Ring Compat morphism Restrict app Top   9c6ae4e42d30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenRestrictionFunctionsCompatible.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenRestrictionFunctionsCompatible.lean#L33-L37

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_a1.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.RingCompat
attribute [local instance] algebraOfOver

theorem P2M_GlobalTheory_CompanionTheory_GE_RingCompat_morphismRestrict_appTop___9c6ae4e42d30 {X Z : Scheme.{0}} (φ : Z ⟶ X) (V : X.Opens) (c : Γ(X, ⊤)) :
    (φ ∣_ V).appTop (V.ι.appTop c) = (φ ⁻¹ᵁ V).ι.appTop (φ.appTop c) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«RingCompat».«morphismRestrict_appTop_ι» := P2M_GlobalTheory_CompanionTheory_GE_RingCompat_morphismRestrict_appTop___9c6ae4e42d30
