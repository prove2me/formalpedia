-- Prove2me | solution 1 for Formalism.MainNotions.N.irredOn_fbCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:58:45.545135+00:00
-- url     : https://prove2.me/submissions/22bd3c50-6f54-4ebc-b380-416965eb898b

import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution {Γ : Type} [Group Γ] {p q : ℕ} (h : p = q) (hp : p.Prime) (hq : q.Prime) {a : ℕ}
    (ρ : Γ →* GL (Fin a) (Fb p hp))
    (hρ : @Formalism.CyclotomicNorms.IrredOn a p ⟨hp⟩ Γ _ ρ ⊤) :
    @Formalism.CyclotomicNorms.IrredOn a q ⟨hq⟩ Γ _ (mapRep (fbCast h hp hq).toRingHom ρ) ⊤ := by
  subst h
  have e : mapRep (fbCast rfl hp hq).toRingHom ρ = ρ := by
    ext g i j
    rfl
  rw [e]
  exact hρ
end Formalism.MainNotions.N
