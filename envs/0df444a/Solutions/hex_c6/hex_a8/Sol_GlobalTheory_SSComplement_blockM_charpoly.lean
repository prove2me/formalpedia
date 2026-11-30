-- Prove2me | solution 1 for GlobalTheory.SSComplement.blockM_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:55:53.062258+00:00
-- url     : https://prove2.me/submissions/083a80b8-2f10-4b5c-b0b5-e06b8d20bfd7

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SSComplement
variable {Γ k : Type} [Group Γ] [Field k]
namespace GlobalTheory.SSComplement
theorem _root_.solution {a b n : ℕ} (e0 : Fin a ⊕ Fin b ≃ Fin n) (ρ₁ : Γ →* GL (Fin a) k)
    (ρ₂ : Γ →* GL (Fin b) k) (g : Γ) :
    (blockM e0 ρ₁ ρ₂ g).charpoly =
      (ρ₁ g : Matrix (Fin a) (Fin a) k).charpoly * (ρ₂ g : Matrix (Fin b) (Fin b) k).charpoly := by
  show (Matrix.reindex e0 e0 _).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
end GlobalTheory.SSComplement
