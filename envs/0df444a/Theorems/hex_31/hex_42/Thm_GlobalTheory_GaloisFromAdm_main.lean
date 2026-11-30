-- Prove2me | Theorems.hex_31.hex_42.Thm_GlobalTheory_GaloisFromAdm_main
-- name    : GlobalTheory.GaloisFromAdm.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:35.524136+00:00
-- url     : https://prove2.me/theorems/3142173a-f7c0-5ee6-a7a9-cfa263c28aa9
-- title:
--   Galois From Adm: main
-- statement:
--   The Galois From Adm construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepsCuspidal.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepsCuspidal.lean#L15-L23

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.GaloisFromAdm

theorem GlobalTheory.GaloisFromAdm.main : ∀ D : D7, SumRepresentations.adm2 D → GlobalTheory.BlockComplement.GaloisRepsCusp D := by sorry
