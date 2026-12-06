-- Prove2me | Theorems.hex_2c.hex_44.Thm_GlobalTheory_ThK_PlaneBij_form_swap
-- name    : GlobalTheory.ThK.PlaneBij.form_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:22.381647+00:00
-- url     : https://prove2.me/theorems/2c44c9ab-4bd8-5f58-897c-4df036a06329
-- title:
--   Plane Bij: form swap
-- statement:
--   The Plane Bij construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformBijective.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformBijective.lean#L130-L136

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_f4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformBijective
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneBij
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneBij.form_swap {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (c : E) (hJ : ∀ i j, σ (J j i) = c * J i j) (x y : Fin n → E) :
    σ (form σ J x y) = c * form σ J y x := by sorry
