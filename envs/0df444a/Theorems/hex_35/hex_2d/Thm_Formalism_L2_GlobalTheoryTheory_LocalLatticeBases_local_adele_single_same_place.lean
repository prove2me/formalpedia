-- Prove2me | Theorems.hex_35.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_adele_single_same_place
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_adele_single_same_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:51.248339+00:00
-- url     : https://prove2.me/theorems/352dba24-4ea3-4ce8-85a1-2dc97ac9ab5c
-- title:
--   Local Lattice Bases: local adele single same place
-- statement:
--   The Local Lattice Bases construction uses the local adele single same place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L30-L32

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_adele_single_same_place (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : (localAdeleSingle v x) v = x := by sorry
