-- Prove2me | solution 1 for GlobalTheory.OneForm.semi_asAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:02.461959+00:00
-- url     : https://prove2.me/submissions/980055ce-ed0a-4db6-a172-33bea21c20d2

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_28.hex_d1.Thm_GlobalTheory_OneForm_asAlg_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module K V]
omit [CharZero K]
namespace GlobalTheory.OneForm
theorem _root_.solution {σ : K →+* ℂ} {E : Type} [AddCommGroup E] [Module ℂ E] (r : Representation K G V)
    (ρ : Representation ℂ G E) (ι : V →ₛₗ[σ] E) (hι : ∀ g x, ι (r g x) = ρ g (ι x)) (a : MonoidAlgebra K G) (x : V) :
    ι (r.asAlgebraHom a x) = ∑ g : G, σ (a.coeff g) • ρ g (ι x) := by
  rw [asAlg_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_smulₛₗ, hι]
end GlobalTheory.OneForm
