-- Prove2me | solution 1 for GlobalTheory.Ord2.Rec.crd_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:25:36.894596+00:00
-- url     : https://prove2.me/submissions/6aaded51-bbfa-4ecc-87dd-1576670ed628

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] (c : Coef l)
variable {c}
namespace GlobalTheory.Ord2.Rec
theorem _root_.solution {n : ℕ} (i : Ix c) {x : Qbar l} (hx : x ∈ c.O) :
    crd c n i x = PadicInt.toZModPow n ((bas c).repr ⟨x, hx⟩ i) := by
  unfold crd; rw [dif_pos hx]
end GlobalTheory.Ord2.Rec
