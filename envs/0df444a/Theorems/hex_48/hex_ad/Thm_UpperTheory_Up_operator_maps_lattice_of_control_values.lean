-- Prove2me | Theorems.hex_48.hex_ad.Thm_UpperTheory_Up_operator_maps_lattice_of_control_values
-- name    : UpperTheory.Up_operator_maps_lattice_of_control_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:05.193351+00:00
-- url     : https://prove2.me/theorems/48ad2512-2b6e-4635-9730-79348b6f90f3
-- title:
--   Upper Theory: Up operator maps lattice of control values
-- statement:
--   The Upper Theory construction uses the Up operator maps lattice of control values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/UpOperatorMapsLatticeOfControlValues.lean#L8-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/UpOperatorMapsLatticeOfControlValues.lean#L8-L63

import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpLevel
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_20.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UpOperatorMapsLatticeOfControlValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.Up_operator_maps_lattice_of_control_values :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (O Ω : Type) [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) (m : ℕ) (Λ Λ' : Submodule O Ω), (∀ a ∈ maximalIdeal O, ∀ w ∈ Λ, a • w ∈ Λ') → ∀ F ∈ X.Lat m W Λ, (∀ g i, X.ctrl m W F g i ∈ Λ') → X.UF m W ⟨X.I.z, X.I.z_mem⟩ F ∈ X.Lat m W Λ' := by sorry
