-- Prove2me | Theorems.hex_1e.hex_c1.Thm_UpperTheory_V_Ws_Gys_gysCore
-- name    : UpperTheory.V.Ws.Gys.gysCore
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:06:40.083317+00:00
-- url     : https://prove2.me/theorems/1ec1818b-c4cc-51c4-af47-a81605d590ed
-- title:
--   Gys: gys Core
-- statement:
--   The Gys construction uses the gys Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/GysCore.lean#L9-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/GysCore.lean#L9-L61

import Definitions.hex_c1.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_Descend
import Definitions.hex_f6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SelBig
import Definitions.hex_e3.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SelMem
import Definitions.hex_c4.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_ZunrFin
import Definitions.hex_f1.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CocConj
import Definitions.hex_b2.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_GysCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Gys.gysCore :
    CohomologyHyp → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M], l ≠ 2 → ∀ (ρ : Representation (ZMod (l ^ 1)) (G F Ω) M) (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (Q : Set (HeightOneSpectrum (𝓞 F))), ContAction ρ → ContainsAbove S₀ l → UnrOut ρ S₀ →
      Q.Infinite → (∀ v ∈ Q, TrivAt l ρ v) → ∀ m0 : M, m0 ≠ 0 →
        ∃ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ S, v ∈ S₀ ∨ v ∈ Q) ∧ ∃ c ∈ Zunr ρ S, (∀ v ∈ S₀, ∀ A, IsPlaceOver A v → ∃ m, ∀ g ∈ Dec (F := F) A, c g = ρ g m - m) ∧
          ∃ g, ρ g = 1 ∧ c g ≠ 0 ∧ c g ∈ Submodule.span (ZMod (l ^ 1)) {m0} := by sorry
