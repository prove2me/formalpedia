-- Prove2me | solution 1 for GlobalTheory.SSComplement.ss_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:56:03.333333+00:00
-- url     : https://prove2.me/submissions/49af88e6-8321-4751-9f3b-280b37f61d3e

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
theorem _root_.solution {a : ℕ} (ρ : Γ →* GL (Fin a) k) (c : Γ → k)
    (h : ∀ g v, (ρ g : Matrix (Fin a) (Fin a) k).mulVec v = c g • v) : IsSSRep ρ := by
  intro W _
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  exact ⟨W', fun g v hv => by rw [h]; exact W'.smul_mem _ hv, hW'⟩
end GlobalTheory.SSComplement
