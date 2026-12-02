-- Prove2me | Theorems.hex_21.hex_3b.Thm_Formalism_MainNotions_N_Ln03_K8_graded_class_decomposition
-- name    : Formalism.MainNotions.N.Ln03.K8.graded_class_decomposition
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:52.374566+00:00
-- url     : https://prove2.me/theorems/213bee5d-7ff5-50c0-a22e-5c715a8b2a3a
-- title:
--   K8: graded class decomposition
-- statement:
--   The K8 construction uses the graded class decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GradedClassDecomposition.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GradedClassDecomposition.lean#L26-L51

import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
import Definitions.hex_a3.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GradedClassDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {LL D : Type} [Field LL] [AddCommGroup D] [Module LL D]

theorem Formalism.MainNotions.N.Ln03.K8.graded_class_decomposition (F : ℤ → Submodule LL D)
    (g : ↥(Submodule.pi Set.univ fun k : ℤ => F (-k))) (a b : ℤ)
    (ha : ∀ j < a, (g : ℤ → D) j ∈ F (1 - j)) (hb : ∀ j ≥ b, (g : ℤ → D) j ∈ F (1 - j)) :
    (Submodule.Quotient.mk g : GrQ F) =
      ∑ j ∈ Finset.Ico a b, singleCoeffClass F j ((g : ℤ → D) j) (Submodule.mem_pi.1 g.2 j (Set.mem_univ j)) := by sorry
