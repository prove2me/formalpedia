-- Prove2me | solution 3 for GlobalTheory.IntPair.mem_latV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:51:16.50629+00:00
-- url     : https://prove2.me/submissions/3a645ed2-ee63-4ab3-8fc8-6e9f382dcb78

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_6a.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameRedEquivalence
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_HermLat_mem_isomGrp
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_IntPair_Carry_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntPair
open NumberField Matrix Formalism.BasicNotions Formalism.HermitianLatticeCounting.S6 GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm GlobalTheory.SA
open GlobalTheory.HermLat (perp rs smulLat imLat isomGrp mem_isomGrp IsUnimod)
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) {r g : ℕ}
variable {S} {T T' : E} {A : Matrix (Fin S.rank) (Fin (r + 1)) E} {Λ Λ₁ : Submodule (𝓞 E) (Fin S.rank → E)}
  {s t : S.V ≃ₗ[E] S.V} {F F' G : FlagD (ofHSpace S) r}
theorem solution (x : S.V) : x ∈ latV S Λ ↔ co S x ∈ Λ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold latV; first | tauto | simp_all | grind | aesop)
