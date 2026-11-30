-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Sc.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:12:33.795986+00:00
-- url     : https://prove2.me/submissions/b9c0f563-50f9-4e69-bc76-791191f87184

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
namespace GlobalTheory.AmpleLocal
namespace Sc
theorem _root_.solution {W : Z.Opens} {n : ℕ} {F : Fn Z} (h : Sc U G W n F) (d : ℕ) : Sc U G W (n * d) (F ^ d) := fun i => by
  rw [pow_mul, ← mul_pow]; exact pow_mem (h i) d
end Sc
end GlobalTheory.AmpleLocal
