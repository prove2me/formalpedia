-- Prove2me | solution 1 for Formalism.L2.Th1.Top.HAux.data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:54:28.672149+00:00
-- url     : https://prove2.me/submissions/34e13c3e-0886-4206-b17b-0ef9e58a8b2d

import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementJ
import Definitions.hex_cd.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementE
import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Theorems.hex_74.hex_b9.Thm_Formalism_L2_Th1_Top_HAux_odd_b
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.H (CmOK)
open Formalism.L2.Th1.Top.HAux
namespace Formalism.L2.Th1.Top.HAux
theorem _root_.solution {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} (ha : 0 < a₀) (hdK : 0 < dK) (hOK : CmOK a₀ b₀ c₀ dK) :
    Squarefree dK ∧ dK % 4 = 3 ∧ Formalism.L2.Th1.CM.HasCMBy dK (Formalism.L2.Th1.F.cmPair a₀ b₀ dK ha hdK) := by
  obtain ⟨j, hj⟩ := odd_b hOK
  have h1 := hOK.1
  refine ⟨hOK.2.2.2.squarefree, by have := hOK.2.2.1; omega, ?_⟩
  intro ω hω
  simp only [PeriodPair.lattice, Formalism.L2.Th1.F.cmPair] at hω ⊢
  rw [Submodule.mem_span_pair] at hω ⊢
  obtain ⟨m, n, rfl⟩ := hω
  refine ⟨-m * j - n * c₀, m * a₀ + n * (j + 1), ?_⟩
  have hs : ((Real.sqrt dK : ℝ) : ℂ) ^ 2 = (dK : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1c : 4 * (a₀ : ℂ) * c₀ = (b₀ : ℂ) ^ 2 + dK := by exact_mod_cast h1
  have hb : (b₀ : ℂ) = 2 * j + 1 := by exact_mod_cast hj
  simp only [Formalism.L2.Th1.CM.omegaK, Formalism.L2.Th1.F.cmTheta, zsmul_eq_mul]
  push_cast
  linear_combination (↑m * ↑a₀ / 2) * hb - ↑n * ((((Real.sqrt dK : ℝ) : ℂ) ^ 2 / 4) * hI - (1 / 4) * hs +
    (1 / 4) * h1c + ((↑b₀ + Complex.I * ((Real.sqrt dK : ℝ) : ℂ)) / 4) * hb)
end Formalism.L2.Th1.Top.HAux
