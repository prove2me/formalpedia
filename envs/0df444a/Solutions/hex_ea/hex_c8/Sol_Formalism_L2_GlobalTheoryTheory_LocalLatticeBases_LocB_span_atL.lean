-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.span_atL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:30:51.545212+00:00
-- url     : https://prove2.me/submissions/6d9040c9-2147-4bf4-8d4a-8174543e559e

import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
variable (V : Type) [AddCommGroup V] [Module K V]
attribute [local instance] rlModule
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem _root_.solution (L : Submodule (𝓞 K) V) :
    Submodule.span K (atL l K L : Set V) = Submodule.span K (L : Set V)  := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.span_le_restrictScalars (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.Rl l K) K (L : Set V) hx
  · exact Submodule.span_mono (Submodule.subset_span)

