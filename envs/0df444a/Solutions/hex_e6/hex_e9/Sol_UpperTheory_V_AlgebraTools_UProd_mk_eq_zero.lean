-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.UProd.mk_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:03:05.952323+00:00
-- url     : https://prove2.me/submissions/7186c4c2-ab5f-47dc-a584-1b65bfa6ad8c

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Theorems.hex_0f.hex_13.Thm_UpperTheory_V_AlgebraTools_ULim_mk_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable {F M}
namespace UpperTheory.V.AlgebraTools
namespace UProd
theorem _root_.solution {p : ∀ i, M i} :
    ULim.mk F (fun _ => (⊥ : Ideal R)) M p = 0 ↔ ∀ᶠ i in F, p i = 0 := by
  rw [ULim.mk_eq_zero]
  simp
end UProd
end UpperTheory.V.AlgebraTools
