-- Prove2me | Theorems.hex_14.hex_12.Thm_GlobalTheory_Models_SubModel_exists_ker
-- name    : GlobalTheory.Models.SubModel.exists_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:44.308678+00:00
-- url     : https://prove2.me/theorems/1412f884-1f17-44de-9e39-aff0fc5841b3
-- title:
--   Sub Model: exists ker
-- statement:
--   The Sub Model construction uses the exists ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L12-L31

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddleStatement
import Definitions.hex_e6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.SubModel
variable {k G : Type} [Field k] [Group G]

theorem GlobalTheory.Models.SubModel.exists_ker (A B : Ob k G) (g : (Fin A.m → k) →ₗ[k] (Fin B.m → k)) (hg : IsHom A B g) :
    ∃ (K : Ob k G) (i : (Fin K.m → k) →ₗ[k] (Fin A.m → k)),
      IsHom K A i ∧ Function.Injective i ∧ Function.Exact i g := by sorry
