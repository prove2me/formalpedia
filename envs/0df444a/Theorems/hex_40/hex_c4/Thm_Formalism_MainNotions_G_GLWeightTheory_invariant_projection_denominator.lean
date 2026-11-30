-- Prove2me | Theorems.hex_40.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_denominator
-- name    : Formalism.MainNotions.G.GLWeightTheory.invariant_projection_denominator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:42:46.020053+00:00
-- url     : https://prove2.me/theorems/40c4253c-bde3-54b0-b640-c08b4aa5f43c
-- title:
--   GLWeight Theory: invariant projection denominator
-- statement:
--   The GLWeight Theory construction uses the invariant projection denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionExtremalFormula.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionExtremalFormula.lean#L41-L59

import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.invariant_projection_denominator (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h5 : adm5 D) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (n : ℕ) (V : Type) [AddCommGroup V]
    [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V] [FiniteDimensional (KK O) V]
    (E : GLOps n (KK O) V) (hE : IsGLRep E) (M : Submodule O V) (hM : UZLattice E M)
    (Inv : Module.End (KK O) V) (hInv : IsInvProj E Inv) (L : ℕ)
    (hL : ∀ (k : ℕ) (a b : Fin n), a ≠ b → weightSp E 0 ≠ ⊥ → weightSp E ((k : ℤ) • rootW a b) ≠ ⊥ → k ≤ L)
    (x : V) (hx : x ∈ M) : ((p : O) ^ (N0 n * deF p n L)) • Inv x ∈ M := by sorry
