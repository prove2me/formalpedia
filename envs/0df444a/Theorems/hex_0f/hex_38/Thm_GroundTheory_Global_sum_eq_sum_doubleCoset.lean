-- Prove2me | Theorems.hex_0f.hex_38.Thm_GroundTheory_Global_sum_eq_sum_doubleCoset
-- name    : GroundTheory.Global.sum_eq_sum_doubleCoset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:27:50.881041+00:00
-- url     : https://prove2.me/theorems/0f38ec6b-3040-5e69-8f70-93fe61530eb7
-- title:
--   Global: sum eq sum double Coset
-- statement:
--   The Global construction uses the sum eq sum double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L237-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L237-L255

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
open Classical

theorem GroundTheory.Global.sum_eq_sum_doubleCoset {G : Type*} [Group G] [Fintype G] (H D : Subgroup G) (F : G → ℂ)
    (hF : ∀ x : G, ∀ h ∈ H, ∀ e ∈ D, F (h * x * e) = F x) :
    ∑ t : G, F t = ∑ q : DoubleCoset.Quotient (H : Set G) D,
      (Nat.card H * Nat.card D : ℂ) /
        Nat.card ((MulAut.conj q.out⁻¹ • H : Subgroup G).subgroupOf D) * F q.out := by sorry
