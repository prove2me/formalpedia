-- Prove2me | Theorems.hex_17.hex_db.Thm_UpperTheory_TNZ_ScalarInertia_eq_algebraMap_of_charpoly
-- name    : UpperTheory.TNZ.ScalarInertia.eq_algebraMap_of_charpoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:16:36.791302+00:00
-- url     : https://prove2.me/theorems/17dbb48d-8a26-5e96-b4d4-19c5f37c9c49
-- title:
--   Scalar Inertia: eq algebra Map of charpoly
-- statement:
--   The Scalar Inertia construction uses the eq algebra Map of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L12-L22

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_6e.hex_b0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarInertia
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.ScalarInertia

theorem UpperTheory.TNZ.ScalarInertia.eq_algebraMap_of_charpoly {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : End ℂ V) (hs : f.IsSemisimple) (c : ℂ) (m : ℕ) (hc : f.charpoly = (X - C c) ^ m) :
    f = algebraMap ℂ (End ℂ V) c := by sorry
