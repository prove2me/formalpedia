-- Prove2me | Theorems.hex_16.hex_c7.Thm_GlobalTheory_TwistLabel_prod_scaleRoots
-- name    : GlobalTheory.TwistLabel.prod_scaleRoots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:21.165251+00:00
-- url     : https://prove2.me/theorems/16c7307d-3d10-5165-abaa-34fe138387dd
-- title:
--   Twist Label: prod scale Roots
-- statement:
--   The Twist Label construction uses the prod scale Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelTwistMultipliesRootsOfTameLabels.lean#L27-L35

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTwistMultipliesRootsOfTameLabels
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.TwistLabel

theorem GlobalTheory.TwistLabel.prod_scaleRoots {α : Type*} (s : Multiset α) (f : α → ℂ) (c : ℂ) :
    ((s.map fun x => X - C (f x)).prod).scaleRoots c = (s.map fun x => X - C (f x * c)).prod := by sorry
