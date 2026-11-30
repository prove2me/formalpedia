-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:44:38.400802+00:00
-- url     : https://prove2.me/submissions/ddf2fdc0-dbe2-40a0-9fea-0b4778ee90b1

import Definitions.hex_58.hex_de.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreGm
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Theorems.hex_b0.hex_3f.Thm_Deduction_CharacterBalanceMoves_core
import Theorems.hex_38.hex_8b.Thm_P2M_UpperTheory_Comparison__core_gm_982372504d38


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
theorem _root_.solution
    (h : ∀ {eps : ℝ} (Fm : Fam eps) (eD eL K cHH eK CL x : ℝ), Tied Fm eD eL K cHH eK CL x → FamCoreConstantBounds (core Fm) eD eL K cHH eK x)
    (Λ : Level) : ChebyshevInequalityOnWindows @core @Tied Λ := by
  rintro eD eL eps he Fm ⟨C, xE, hE⟩ ⟨K, cHH, eK, CL, x0, hT⟩
  obtain ⟨x1, hx1⟩ := core_gm Λ eD eL K cHH eK C eps he
  refine ⟨max x1 (max x0 xE), fun x hx hw => ?_⟩
  have b := le_of_max_le_right hx
  obtain ⟨i, hi⟩ := h Fm _ _ _ _ _ _ _ (hT x (le_of_max_le_left b) hw)
  exact hx1 x (le_of_max_le_left hx) _ ((core Fm).D x i).host.toHostAx _ (hE x (le_of_max_le_right b) i) hi
end UpperTheory.Comparison₂
