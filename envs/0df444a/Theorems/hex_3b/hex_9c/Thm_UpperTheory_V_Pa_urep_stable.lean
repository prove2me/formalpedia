-- Prove2me | Theorems.hex_3b.hex_9c.Thm_UpperTheory_V_Pa_urep_stable
-- name    : UpperTheory.V.Pa.urep_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:00.978684+00:00
-- url     : https://prove2.me/theorems/3b9ce570-1139-57c9-8d41-75a15159821c
-- title:
--   Pa: urep stable
-- statement:
--   The Pa construction uses the urep stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/UrepStable.lean#L96-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/UrepStable.lean#L96-L175

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_79.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GGram
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8e.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DOfRep
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_14.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDetOfRep
import Definitions.hex_d7.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_UrepStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct

theorem UpperTheory.V.Pa.urep_stable :
    ∀ {l : ℕ} [Fact l.Prime] {L : Loc} {G G0 : Glob l L} {h : G.Hom G0} {n : ℕ} {x : NP G0.frame n} {B : Type} [CommRing B] [IsLocalRing B] {D : GDet n B G.G₀} {I : Set (MonoidAlgebra B G.G₀)} {Bh : Type} [CommRing Bh] [IsLocalRing Bh] [Algebra B Bh] {rF : Bh →+* FractionRing x.A} {e : G.G₀ →* Bˣ} (V : URep h x D I Bh rF e), ∀ Q : Ideal Bh, Q.IsPrime → (DiscSt (D.map (algebraMap B Bh)) Q ↔ x.a = n ∨ ∃ y ∈ V.N, ∃ z ∈ V.N, ∃ b : Bh, b ∉ Q ∧ y * z = algebraMap Bh V.AA b) := by sorry
