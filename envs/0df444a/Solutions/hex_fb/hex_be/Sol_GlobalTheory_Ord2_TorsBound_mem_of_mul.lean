-- Prove2me | solution 1 for GlobalTheory.Ord2.TorsBound.mem_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T14:24:29.474169+00:00
-- url     : https://prove2.me/submissions/fa469be1-95a8-4d05-ad07-22d41284c78e

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBound
import Theorems.hex_56.hex_64.Thm_GlobalTheory_Ord2_mem_coefO_of_memE_norm_le_one
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TorsBound
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.TorsBound
theorem _root_.solution (c : Coef l) (k : ℕ) {a : Qbar l} (ha : ((l : ℕ) : Qbar l) ^ k * a ∈ c.O) (hn : ‖a‖ ≤ 1) :
    a ∈ c.O :=
  mem_coefO_of_memE_norm_le_one l c a ⟨k, ha⟩ hn
end GlobalTheory.Ord2.TorsBound
