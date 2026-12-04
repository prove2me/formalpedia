-- Prove2me | solution 1 for GlobalTheory.Decompl.Near.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:32:52.642169+00:00
-- url     : https://prove2.me/submissions/eafb5c15-bc64-4152-aecf-f6a6b9344303

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_c9.hex_37.Thm_GlobalTheory_Decompl_Near_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
variable {ι p t}
namespace GlobalTheory.Decompl
namespace Near
theorem _root_.solution {m : ℕ} {x y : R} (hx : Near ι p t m x) (hy : Near ι p t m y) :
    Near ι p t m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
end Near
end GlobalTheory.Decompl
