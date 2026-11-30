-- Prove2me | solution 1 for GlobalTheory.StabOrbit.latHat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:29.579498+00:00
-- url     : https://prove2.me/submissions/a58c4f8f-618b-4266-b9bd-a5e9cce0470b

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StabOrbit
open scoped TensorProduct Pointwise Matrix
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
omit [NumberField E]
namespace GlobalTheory.StabOrbit
theorem _root_.solution {S T : Set (Fin M → E)} (h : S ⊆ T) : latHat F E S ≤ latHat F E T :=
  AddSubgroup.closure_mono fun _ ⟨a, ha, x, hx, e⟩ => ⟨a, ha, x, h hx, e⟩
end GlobalTheory.StabOrbit
