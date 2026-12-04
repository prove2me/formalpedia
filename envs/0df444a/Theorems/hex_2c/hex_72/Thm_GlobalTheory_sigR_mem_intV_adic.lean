-- Prove2me | Theorems.hex_2c.hex_72.Thm_GlobalTheory_sigR_mem_intV_adic
-- name    : GlobalTheory.sigR_mem_intV_adic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:11.681788+00:00
-- url     : https://prove2.me/theorems/2c72ac72-d08c-515e-a7e8-f8274989d555
-- title:
--   Global Theory: sig R mem int V adic
-- statement:
--   The Global Theory construction uses the sig R mem int V adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelActsTriviallyOnDiscriminantGroup.lean#L20-L35

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_a5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelActsTriviallyOnDiscriminantGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.sigR_mem_intV_adic (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {s : E ⊗[F] v.adicCompletion F}
    (hs : s ∈ intV E v) : sigR σ (v.adicCompletion F) s ∈ intV E v := by sorry
