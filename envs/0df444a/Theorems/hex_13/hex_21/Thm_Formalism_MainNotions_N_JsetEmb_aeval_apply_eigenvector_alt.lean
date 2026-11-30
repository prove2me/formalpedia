-- Prove2me | Theorems.hex_13.hex_21.Thm_Formalism_MainNotions_N_JsetEmb_aeval_apply_eigenvector_alt
-- name    : Formalism.MainNotions.N.JsetEmb.aeval_apply_eigenvector_alt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:03:00.966643+00:00
-- url     : https://prove2.me/theorems/132131a7-bf71-5b83-b08e-a564baef9b95
-- title:
--   Jset Emb: aeval apply eigenvector alt
-- statement:
--   The Jset Emb construction uses the aeval apply eigenvector alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L55-L57

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]

theorem Formalism.MainNotions.N.JsetEmb.aeval_apply_eigenvector_alt (T : Module.End LL M) (a : LL) (y : M) (hy : T y = a • y) (p : LL[X]) :
    aeval T p y = p.eval a • y := by sorry
