-- Prove2me | Theorems.hex_43.hex_15.Thm_Formalism_MainNotions_SumRepresentations_inertiaCharpoly_eq_of_iso
-- name    : Formalism.MainNotions.SumRepresentations.inertiaCharpoly_eq_of_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:30:26.523644+00:00
-- url     : https://prove2.me/theorems/4315f771-4bc9-464b-acdb-d12223436828
-- title:
--   Sum Representations: inertia Charpoly eq of iso
-- statement:
--   The Sum Representations construction uses the inertia Charpoly eq of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L491-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L491-L499

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.inertiaCharpoly_eq_of_iso (hT : At.TieLab N A) (k : Fin 2) (v : N.PlG k) (Sig : List (Part A.CG)) :
    A.items₂ k (A.plGw k v) (isoLoc N A Sig (A.plGw k v)) =
      (Sig.map fun p => A.items₂ k (A.plGw k v) (A.locG p.π (A.plGw k v)) ^ p.d).prod := by sorry
