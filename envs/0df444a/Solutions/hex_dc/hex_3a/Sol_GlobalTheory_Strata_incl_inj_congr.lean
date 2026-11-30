-- Prove2me | solution 1 for GlobalTheory.Strata.incl_inj_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:20.549812+00:00
-- url     : https://prove2.me/submissions/0d3cd29f-bfa9-4011-964f-1529962fda94

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
namespace GlobalTheory.Strata
theorem _root_.solution {s : ℕ} {A : Finset ι} {T T' : Idx ι s} (e : T.1 = T'.1) (h : T.1 ⊆ A) (h' : T'.1 ⊆ A) :
    incl I h ≫ inj I T = incl I h' ≫ inj I T' := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨T', hT'⟩ := T'
  simp only at e
  subst e
  rfl
end GlobalTheory.Strata
