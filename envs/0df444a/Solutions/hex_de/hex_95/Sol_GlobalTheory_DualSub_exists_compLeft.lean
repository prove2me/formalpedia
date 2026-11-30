-- Prove2me | solution 1 for GlobalTheory.DualSub.exists_compLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:38:36.083044+00:00
-- url     : https://prove2.me/submissions/87548cfa-73c3-4896-9a1d-3a245ff23f26

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BkOnLeMapOfSurjectiveStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_f2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualSelmerClassFromCoeffsKilledByMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.DualSub
namespace GlobalTheory.DualSub
theorem _root_.solution {A Y Y' : Type} [CommRing A] [AddCommGroup Y] [Module A Y] [AddCommGroup Y'] [Module A Y'] {r : ℕ}
    (e : Y →ₗ[A] Y') (m : Fin r → Y') (h : ∀ a, m a ∈ LinearMap.range e) : ∃ m', e.compLeft (Fin r) m' = m := by
  choose m' hm' using h
  exact ⟨m', funext hm'⟩
end GlobalTheory.DualSub
