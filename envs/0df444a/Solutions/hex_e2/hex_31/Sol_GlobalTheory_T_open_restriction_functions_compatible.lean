-- Prove2me | solution 1 for GlobalTheory.T.open_restriction_functions_compatible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:24:30.090884+00:00
-- url     : https://prove2.me/submissions/b83f0370-b464-461a-b07b-9bafe3b21603

import Mathlib
import Definitions.hex_a1.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatible
import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_6f.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatibleStatement
import Theorems.hex_8e.hex_9a.Thm_GlobalTheory_CompanionTheory_GE_RingCompat_toFunctions_preimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
set_option maxHeartbeats 1000000
theorem solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X), φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ (V : X.Opens) (hV : IsAffineOpen V) [IsNoetherianRing Γ(X, V)], letI : (φ ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(X, V))) := ⟨φ ∣_ V ≫ hV.isoSpec.hom⟩; ∀ (W : (φ ⁻¹ᵁ V).toScheme.Opens) (a : A), ((φ ⁻¹ᵁ V).ι.appIso W).hom (toFunctions (A := A) ((φ ⁻¹ᵁ V).ι ''ᵁ W) a) = toFunctions (A := Γ(X, V)) W (toFunctions (A := A) V a) := by
  first | exact @GlobalTheory.CompanionTheory.GE.RingCompat.toFunctions_preimage | exact GlobalTheory.CompanionTheory.GE.RingCompat.toFunctions_preimage | (intros; apply GlobalTheory.CompanionTheory.GE.RingCompat.toFunctions_preimage <;> assumption)
