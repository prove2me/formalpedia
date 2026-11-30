-- Prove2me | Theorems.hex_1e.hex_61.Thm_UpperTheory_V_Base_qoFacts
-- name    : UpperTheory.V.Base.qoFacts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:56.691731+00:00
-- url     : https://prove2.me/theorems/1e612cdd-8836-549e-92e9-f909bc14eba9
-- title:
--   Base: qo Facts
-- statement:
--   The Base construction uses the qo Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/QoFacts.lean#L218-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/QoFacts.lean#L218-L246

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_80.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_RestrictScalarsTwistInvOver
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base
open TensorProduct nonZeroDivisors

theorem UpperTheory.V.Base.qoFacts :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O],
      (∀ m : QO l O, Module.length O (Submodule.span O {m}) ≠ ⊤) ∧ (∀ m : QO l O, ∃ n : ℕ, l ^ n • m = 0) ∧
      (∀ a : O, a ≠ 0 → ∀ m : QO l O, ∃ m' : QO l O, a • m' = m) ∧
      ∀ a : O, Module.length O (LinearMap.ker (a • (LinearMap.id : QO l O →ₗ[O] QO l O))) = IsDiscreteValuationRing.addVal O a := by sorry
