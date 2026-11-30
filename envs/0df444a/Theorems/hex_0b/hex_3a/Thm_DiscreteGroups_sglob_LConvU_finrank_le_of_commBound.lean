-- Prove2me | Theorems.hex_0b.hex_3a.Thm_DiscreteGroups_sglob_LConvU_finrank_le_of_commBound
-- name    : DiscreteGroups.sglob.LConvU.finrank_le_of_commBound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:27:40.35199+00:00
-- url     : https://prove2.me/theorems/0b3aca6e-8b7c-55e8-9144-66ece5a661c8
-- title:
--   LConv U: finrank le of comm Bound
-- statement:
--   The LConv U construction uses the finrank le of comm Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnif.lean#L51-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnif.lean#L51-L123

import Mathlib
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Definitions.hex_ce.hex_43.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan GroundTheory.Automorphic.Parabolic Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  (hρ : GroundTheory.Automorphic.IsSmooth ρ) {r : ℕ}
  (hKc : IsCompact (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
  (hKo : IsOpen (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
include hρ hKc hKo
local notation "Kr" => GLnLocal.congruenceSubgroup F n r
local notation "K0" => GLnLocal.integralGL F n
local notation "W" => fixedVectors ρ (GLnLocal.congruenceSubgroup F n r)
local notation "T" => hop ρ hρ hKc hKo

theorem DiscreteGroups.sglob.LConvU.finrank_le_of_commBound (hr : 1 ≤ r) [ρ.IsIrreducible] [FiniteDimensional ℂ W]
    [Fintype (K0 ⧸ (Kr).subgroupOf K0)] {c : ℕ}
    (hc : ∀ a : Fin (n + 1) → Module.End ℂ W, (∀ i j, a i * a j = a j * a i) →
      2 * Fintype.card (K0 ⧸ (Kr).subgroupOf K0) ^ 2 *
          Module.finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤
        Module.finrank ℂ W ^ 2 + c * Module.finrank ℂ W) :
    Module.finrank ℂ W ≤ c := by sorry
