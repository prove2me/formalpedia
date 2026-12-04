-- Prove2me | solution 1 for GlobalTheory.TopStep.det_glint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:21.554279+00:00
-- url     : https://prove2.me/submissions/28230ac9-8731-4d2e-a119-03a119d0681c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_01.hex_8f.Thm_GlobalTheory_TopStep_det_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution (k : GLint E n P) :
    IntAt P ((LinearEquiv.det k.1 : Eˣ) : E) ∧ redP P ((LinearEquiv.det k.1 : Eˣ) : E) = (redMat k).det := by
  have h1 : ((LinearEquiv.det k.1 : Eˣ) : E) = (LinearMap.toMatrix' (k.1 : Sp E n →ₗ[E] Sp E n)).det := by
    rw [LinearEquiv.coe_det, LinearMap.det_toMatrix']
  rw [h1]
  have h2 : ∀ i j, LinearMap.toMatrix' (k.1 : Sp E n →ₗ[E] Sp E n) i j = k.1 (Pi.single j 1) i := fun i j => by
    rw [LinearMap.toMatrix'_apply]
    rfl
  have h3 := det_int (P := P) (A := LinearMap.toMatrix' (k.1 : Sp E n →ₗ[E] Sp E n)) fun i j => h2 i j ▸ glint_entry k i j
  refine ⟨h3.1, h3.2.trans ?_⟩
  congr 1
end GlobalTheory.TopStep
