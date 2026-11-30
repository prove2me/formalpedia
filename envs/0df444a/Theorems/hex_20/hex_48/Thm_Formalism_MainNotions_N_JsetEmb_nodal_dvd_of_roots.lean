-- Prove2me | Theorems.hex_20.hex_48.Thm_Formalism_MainNotions_N_JsetEmb_nodal_dvd_of_roots
-- name    : Formalism.MainNotions.N.JsetEmb.nodal_dvd_of_roots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:17:11.021963+00:00
-- url     : https://prove2.me/theorems/2048ffee-d75c-4c36-85eb-8cafb7ec5225
-- title:
--   Jset Emb: nodal dvd of roots
-- statement:
--   The Jset Emb construction uses the nodal dvd of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L45-L49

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

theorem Formalism.MainNotions.N.JsetEmb.nodal_dvd_of_roots {ι : Type*} [Fintype ι] {v : ι → LL} (hv : Function.Injective v)
    {P : LL[X]} (hP : ∀ i, P.eval (v i) = 0) : Lagrange.nodal Finset.univ v ∣ P := by sorry
