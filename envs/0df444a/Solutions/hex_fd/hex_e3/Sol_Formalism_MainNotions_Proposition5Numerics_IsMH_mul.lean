-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.IsMH.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:32.107193+00:00
-- url     : https://prove2.me/submissions/873e1313-fe1a-44d2-adb5-47092c79c67e

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_b5.hex_35.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_add
import Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_G_Joints_multideg_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
namespace IsMH
theorem _root_.solution {P Q : MvPolynomial (ι × Fin n) A} {δ ε : ι → ℕ} (hP : IsMH P δ) (hQ : IsMH Q ε) :
    IsMH (P * Q) (fun i => δ i + ε i) := by
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  rw [multideg_add, hP a ha i, hQ b hb i]
end IsMH
end Formalism.MainNotions.Proposition5Numerics
