-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.theta_le_integral_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:43.238124+00:00
-- url     : https://prove2.me/submissions/3ecd4dd2-a81c-4426-8142-60eccbbd0eeb

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_c4.hex_34.Thm_Formalism_MainNotions_IntegralHeckeForms_mem_typeSubspace_iff_unipotent_character

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (Sg : Set (Y.Dat i j b))
    (hSg : Sg ⊆ E.Dat0 i j b) : Th Y i j b Sg ≤ (Fm0 Y i j b).restrictScalars (X.O i) := by
  unfold Th
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_typeSubspace_iff_unipotent_character Y _).2 (E.theta_base_equivariant i j b a (hSg ha))
end Formalism.MainNotions.IntegralHeckeForms
