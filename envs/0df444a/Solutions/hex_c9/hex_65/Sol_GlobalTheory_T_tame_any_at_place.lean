-- Prove2me | solution 1 for GlobalTheory.T.tame_any_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:50.433987+00:00
-- url     : https://prove2.me/submissions/db4edf1e-d136-4ba7-9001-c6146198f024

import Mathlib
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Theorems.hex_55.hex_5c.Thm_GlobalTheory_TypeLeaf_tameAnyAt_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GalAway D → FrobDense D → ∀ (i : D.nd.Loc) (π : D.naut.CG D.R.r) (ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i)), D.naut.csd π → D.naut.ralg π → FullLab D [⟨D.R.r, π, 1⟩] → IsRepOfSig D.nd D.naut i [⟨D.R.r, π, 1⟩] ρ → ∀ k : Fin 2, D.nd.l i ≠ D.host.g k → ∀ v : D.nd.PlG k, TameAnyAt D i [⟨D.R.r, π, 1⟩] ρ k (D.naut.plGw k v) := by
  first | exact @GlobalTheory.TypeLeaf.tameAnyAt_fixed | exact GlobalTheory.TypeLeaf.tameAnyAt_fixed | (intros; apply GlobalTheory.TypeLeaf.tameAnyAt_fixed <;> assumption)
end _root_.GlobalTheory.T
