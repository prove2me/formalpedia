-- Prove2me | Theorems.hex_1a.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_extension_matrix_mul_gram
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_matrix_mul_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T11:16:16.819744+00:00
-- url     : https://prove2.me/theorems/1aef57f5-248d-50a5-9b2c-39e736b1e789
-- title:
--   Local Lattice Bases: local extension matrix mul gram
-- statement:
--   The Local Lattice Bases construction uses the local extension matrix mul gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L132-L135

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_matrix_mul_gram (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) (J : Matrix (Fin n) (Fin n) E) :
    localExtensionMatrix v M * J.map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) = localExtensionMatrix v (M * J.map (inclE (F := F) (v.adicCompletion F))) := by sorry
