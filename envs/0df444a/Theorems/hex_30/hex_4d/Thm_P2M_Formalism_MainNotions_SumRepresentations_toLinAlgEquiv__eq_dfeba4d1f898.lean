-- Prove2me | Theorems.hex_30.hex_4d.Thm_P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898
-- name    : P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:10:50.62734+00:00
-- url     : https://prove2.me/theorems/304d8b2d-9989-57c1-89ab-fbacb0961066
-- title:
--   P2 M Formalism Main Notions Sum Representations to Lin Alg Equiv  eq dfeba4d1f898: P2 M Formalism Main Notions Sum Representations to Lin Alg Equiv  eq dfeba4d1f898
-- statement:
--   The P2 M Formalism Main Notions Sum Representations to Lin Alg Equiv  eq dfeba4d1f898 construction uses the P2 M Formalism Main Notions Sum Representations to Lin Alg Equiv  eq dfeba4d1f898 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1023-L1024
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1023-L1024

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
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

theorem P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898 {K : Type} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    (Matrix.toLinAlgEquiv' M : Module.End K (Fin n → K)) = Matrix.toLin' M := by sorry

alias «Formalism».«MainNotions».«SumRepresentations».«toLinAlgEquiv'_eq» := P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898
