-- Prove2me | Theorems.hex_48.hex_2e.Thm_GlobalTheory_EtaJoin_SpecProj_specPr_of_zSpec_typeTie
-- name    : GlobalTheory.EtaJoin.SpecProj.specPr_of_zSpec_typeTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:02.395491+00:00
-- url     : https://prove2.me/theorems/482e8ad1-2487-52c9-b985-b3c7ef5cb20f
-- title:
--   Spec Proj: spec Pr of z Spec type Tie
-- statement:
--   The Spec Proj construction uses the spec Pr of z Spec type Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecPrOfZSpecTypeTie.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecPrOfZSpecTypeTie.lean#L21-L34

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecPrOfZSpecTypeTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.SpecProj

theorem GlobalTheory.EtaJoin.SpecProj.specPr_of_zSpec_typeTie : ∀ (D : D7) (i : D.nd.Loc), ZSpec D i → TypeTie D i → SpecPr D i := by sorry
