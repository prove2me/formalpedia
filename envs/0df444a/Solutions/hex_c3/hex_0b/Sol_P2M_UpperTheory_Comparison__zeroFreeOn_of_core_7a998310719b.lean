-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:30.105696+00:00
-- url     : https://prove2.me/submissions/162fae4d-f905-4a62-81bd-6dfe290c2adc

import Definitions.hex_58.hex_de.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreGm
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Theorems.hex_ea.hex_6e.Thm_P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
import Theorems.hex_b0.hex_3f.Thm_Deduction_CharacterBalanceMoves_core
import Theorems.hex_1d.hex_52.Thm_Formalism_HC_zeroFreeOn_of_tiedWin
import Theorems.hex_7d.hex_5f.Thm_P2M_UpperTheory_Comparison__formB_6c7ebdcf2338


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
variable {Fam : ℝ → Type 1} {core : ∀ {eps : ℝ}, Fam eps → FamCore eps}
  {Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop}
namespace UpperTheory.Comparison₂
theorem _root_.solution {Q : PChar → Prop}
    (h : ∀ {eps : ℝ} (Fm : Fam eps) (eD eL K cHH eK CL x : ℝ), Tied Fm eD eL K cHH eK CL x → FamCoreConstantBounds (core Fm) eD eL K cHH eK x)
    (hW : ∀ ψ, Q ψ → ∃ (Λ : Level) (la : ℝ), ψ ∈ Λ.KEPT ∧ 1 < la ∧ ChebyshevInequalityAtWindowScale @core @Tied la Λ) : ZeroFreeOn Q :=
  zeroFreeOn_of_tiedWin fun ψ hψ => by
    obtain ⟨Λ, la, a, b, c⟩ := hW ψ hψ
    exact ⟨Λ, la, a, b, windowInequality_of_artinInputs h Λ, formB Λ, c⟩
end UpperTheory.Comparison₂
