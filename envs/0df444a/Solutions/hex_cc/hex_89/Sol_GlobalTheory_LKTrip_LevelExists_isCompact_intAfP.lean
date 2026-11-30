-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.isCompact_intAfP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:24.580658+00:00
-- url     : https://prove2.me/submissions/6f5a145c-3b3d-4021-89b8-258e91bbf277

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Theorems.hex_de.hex_e3.Thm_GlobalTheory_LKTrip_LevelExists_isCompact_intCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution (p : ℕ) : IsCompact (intAfP p : Set (AfP p)) := by
  haveI : ∀ w : AwayP p, CompactSpace (w.1.adicCompletionIntegers ℚ) :=
    fun w => isCompact_iff_compactSpace.mp (isCompact_intCompl w.1)
  let e := RestrictedProduct.homeoTop (R := fun w : AwayP p => w.1.adicCompletion ℚ)
    (A := fun w => (w.1.adicCompletionIntegers ℚ : Set (w.1.adicCompletion ℚ)))
  let f : (Π w : AwayP p, w.1.adicCompletionIntegers ℚ) → AfP p := fun g =>
    RestrictedProduct.inclusion (fun w : AwayP p => w.1.adicCompletion ℚ)
      (fun w => (w.1.adicCompletionIntegers ℚ : Set (w.1.adicCompletion ℚ))) le_top (e g)
  have hf : Continuous f :=
    (RestrictedProduct.continuous_inclusion le_top).comp e.continuous
  have hset : (intAfP p : Set (AfP p)) = Set.range f := by
    ext x
    constructor
    · intro hx
      exact ⟨fun w => ⟨(rp x).1 w, hx w⟩, rfl⟩
    · rintro ⟨g, rfl⟩ w
      exact (g w).2
  rw [hset]
  exact isCompact_range hf
end GlobalTheory.LKTrip.LevelExists
