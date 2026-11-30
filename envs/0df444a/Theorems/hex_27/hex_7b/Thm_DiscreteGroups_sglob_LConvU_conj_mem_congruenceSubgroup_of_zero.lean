-- Prove2me | Theorems.hex_27.hex_7b.Thm_DiscreteGroups_sglob_LConvU_conj_mem_congruenceSubgroup_of_zero
-- name    : DiscreteGroups.sglob.LConvU.conj_mem_congruenceSubgroup_of_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:16:30.337391+00:00
-- url     : https://prove2.me/theorems/277b6672-fa13-5636-a24d-d4c418a03545
-- title:
--   LConv U: conj mem congruence Subgroup of zero
-- statement:
--   The LConv U construction uses the conj mem congruence Subgroup of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L43-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L43-L82

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem DiscreteGroups.sglob.LConvU.conj_mem_congruenceSubgroup_of_zero {r : ℕ} (c : Fin n → ℤ) (H : Subgroup (GL (Fin n) F))
    (hH : H ≤ GLnLocal.congruenceSubgroup F n r) (hz : ∀ x ∈ H, ∀ i j, c i < c j → x i j = 0)
    {x : GL (Fin n) F} (hx : x ∈ H) :
    diagPow F n c * x * (diagPow F n c)⁻¹ ∈ GLnLocal.congruenceSubgroup F n r := by sorry
