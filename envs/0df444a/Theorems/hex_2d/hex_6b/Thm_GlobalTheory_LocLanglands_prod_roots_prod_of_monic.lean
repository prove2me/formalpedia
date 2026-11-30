-- Prove2me | Theorems.hex_2d.hex_6b.Thm_GlobalTheory_LocLanglands_prod_roots_prod_of_monic
-- name    : GlobalTheory.LocLanglands.prod_roots_prod_of_monic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:23.141067+00:00
-- url     : https://prove2.me/theorems/2d6bf1a8-8e1b-58a7-975f-0629aec642b1
-- title:
--   Loc Langlands: prod roots prod of monic
-- statement:
--   The Loc Langlands construction uses the prod roots prod of monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionCentralCharacter.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionCentralCharacter.lean#L16-L22

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_6a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupportStatement
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsExtensionPreservesCuspidal
import Definitions.hex_07.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsExtensionCentralCharacter
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands

theorem GlobalTheory.LocLanglands.prod_roots_prod_of_monic {ι : Type*} (s : Multiset ι) (p : ι → ℂ[X]) (hp : ∀ i, (p i).Monic) :
    (s.map p).prod.roots.prod = (s.map fun i => (p i).roots.prod).prod := by sorry
