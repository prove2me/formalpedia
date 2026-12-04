-- Prove2me | Theorems.hex_12.hex_c9.Thm_GroundTheory_ProfCoh_CyclotomicLayer_dvd_natCard_of_forall_pow_dvd_orderOf
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.dvd_natCard_of_forall_pow_dvd_orderOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:10.902152+00:00
-- url     : https://prove2.me/theorems/12c9ab9c-4fc9-521c-a28a-22131107a6c1
-- title:
--   Cyclotomic Layer: dvd nat Card of forall pow dvd order Of
-- statement:
--   The Cyclotomic Layer construction uses the dvd nat Card of forall pow dvd order Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees.lean#L90-L103

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer

theorem GroundTheory.ProfCoh.CyclotomicLayer.dvd_natCard_of_forall_pow_dvd_orderOf {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    {m : ℕ} (hm : m ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → ∃ y ∈ A, q ^ m.factorization q ∣ orderOf y) :
    m ∣ Nat.card A := by sorry
