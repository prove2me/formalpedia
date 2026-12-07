-- Prove2me | Theorems.hex_42.hex_b1.Thm_P2M_GlobalTheory_T_inertia_conj_mem_smul__f411dae78c6f
-- name    : P2M_GlobalTheory_T_inertia_conj_mem_smul__f411dae78c6f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:08.840604+00:00
-- url     : https://prove2.me/theorems/42b13cf0-309b-53ff-b7d5-5cc0e20948ff
-- title:
--   P2 M Global Theory T inertia conj mem smul  f411dae78c6f: P2 M Global Theory T inertia conj mem smul  f411dae78c6f
-- statement:
--   The P2 M Global Theory T inertia conj mem smul  f411dae78c6f construction uses the P2 M Global Theory T inertia conj mem smul  f411dae78c6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaConjMemSmulStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaConjMemSmulStatement.lean#L10-L11

import Mathlib
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaConjMemSmul
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_89.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaConjMemSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_inertia_conj_mem_smul__f411dae78c6f : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (V : ValuationSubring Ω) (g σ : Ω ≃ₐ[K] Ω), σ ∈ inertia K V → g * σ * g⁻¹ ∈ inertia K (g • V) := by sorry

alias «GlobalTheory».«T».«inertia_conj_mem_smul'» := P2M_GlobalTheory_T_inertia_conj_mem_smul__f411dae78c6f
