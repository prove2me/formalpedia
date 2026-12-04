-- Prove2me | solution 1 for UpperTheory.V.Ws.Set2.mem_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:18.356172+00:00
-- url     : https://prove2.me/submissions/b5baa63f-2219-4f30-9f2f-281853352877

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
open UpperTheory.V.Ws.Set2
variable {D : Raw Ω c} (X : Set2 D)
namespace UpperTheory.V.Ws.Set2
theorem _root_.solution {g : G ℚ Ω} :
    g ∈ X.H ↔ Raw.bar D.Psi g = ((X.φ g : ℤ) : ResidueField c.O) ∧ X.η g = X.η' g ∧ X.κ g = 1 :=
  ⟨fun h => ⟨congrArg Units.val h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨Units.ext h.1, h.2.1⟩, h.2.2⟩⟩
end UpperTheory.V.Ws.Set2
