-- Prove2me | Theorems.hex_35.hex_09.Thm_UpperTheory_V_UnitaryThreeInertia_rig_sub
-- name    : UpperTheory.V.UnitaryThreeInertia.rig_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:44:26.96332+00:00
-- url     : https://prove2.me/theorems/3509e9d8-69dd-5ee5-b874-ffc04d74ba5d
-- title:
--   Unitary Three Inertia: rig sub
-- statement:
--   The Unitary Three Inertia construction uses the rig sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RigSub.lean#L47-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RigSub.lean#L47-L131

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostOk
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_2a.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RigSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.rig_sub :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), HostData l e ψ o₁ → ∀ (S : Finset Pl) (A : S → ValuationSubring Ω) (F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S), IsHostFrame Ω c e ψ S A F → ∃ H : Subgroup (F.D F.vl), H.Normal ∧ IsOpen (H : Set (F.D F.vl)) ∧ H ≤ (F.ηv F.vl).ker ∧ (∀ s ∈ H, s ∈ F.Iv F.vl → F.Ψv F.vl s = UpperTheory.V.Base.chiO ℚ Ω l c.O (s : Formalism.ConjugateSelfDual.G ℚ Ω) ^ (e : ℤ)) ∧ ∃ g ∈ H, IsUnit ((F.Ψv F.vl g : c.O) ^ 2 - 1) ∧ ‖((cycZ ℚ Ω l (g : Formalism.ConjugateSelfDual.G ℚ Ω) : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ < 1 := by sorry
