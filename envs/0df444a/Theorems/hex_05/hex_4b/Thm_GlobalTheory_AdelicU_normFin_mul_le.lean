-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_AdelicU_normFin_mul_le
-- name    : GlobalTheory.AdelicU.normFin_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:34:03.909424+00:00
-- url     : https://prove2.me/theorems/054b744c-1ecf-5e5d-a32c-20f54879aa4f
-- title:
--   Adelic U: norm Fin mul le
-- statement:
--   The Adelic U construction uses the norm Fin mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L172-L176

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.AdelicU.normFin_mul_le {m n p : Type} [Fintype m] [Fintype n] [Fintype p] (x : Matrix m n (Fv F v ⊗[F] E))
    (y : Matrix n p (Fv F v ⊗[F] E)) : normFin F v (x * y) ≤ normFin F v x * normFin F v y := by sorry
