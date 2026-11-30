-- Prove2me | solution 1 for GlobalTheory.T.pairing_kernel_le_of_saturated_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:23.242676+00:00
-- url     : https://prove2.me/submissions/9861180d-6d87-4070-8d34-0d80e7a8ff17

import Mathlib
import Definitions.hex_c9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingKernelLeOfSaturatedSubmodule
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_6a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingKernelLeOfSaturatedSubmoduleStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_79.hex_54.Thm_GlobalTheory_PairCount_pair_kernel_le
import Theorems.hex_63.hex_cc.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I J : Fin 2 → Type) [∀ g, Fintype (I g)] [∀ g, Fintype (J g)] (X : RowData C V d I J) (g : Fin 2) (a' : ZMod d), ¬ X.big g a' → ∀ U' : Fin X.n → I (1 - g) → C, X.SatIn (1 - g) a' U' → ∀ (N : ℕ) (ψ : Fin N → J g → C), (∀ ν κ, V.Ge 0 (ψ ν κ)) → (∀ ν κ, (X.G g).ty (Sum.inr κ) ≠ a' → ψ ν κ = 0) → IndepMod V ψ → (∀ ν b, V.MM (∑ κ : J g, ∑ k : I (1 - g), ψ ν κ * X.pair g κ k * U' b k)) → N ≤ X.j := by
  first | exact @GlobalTheory.PairCount.pair_kernel_le | exact GlobalTheory.PairCount.pair_kernel_le | (intros; apply GlobalTheory.PairCount.pair_kernel_le <;> assumption)
end _root_.GlobalTheory.T
