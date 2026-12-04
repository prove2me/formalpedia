-- Prove2me | Theorems.hex_19.hex_a9.Thm_GlobalTheory_CuspGeo_hform_eq_dot
-- name    : GlobalTheory.CuspGeo.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:56:34.641303+00:00
-- url     : https://prove2.me/theorems/19a9c472-dcdb-5056-9199-1693c552d2c1
-- title:
--   Cusp Geo: hform eq dot
-- statement:
--   The Cusp Geo construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ShortVectorCuspUnipotentCoverAllInstances.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ShortVectorCuspUnipotentCoverAllInstances.lean#L17-L21

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_40.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShortVectorCuspUnipotentCoverAllInstances
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.CuspGeo
variable (I : AutInst)

theorem GlobalTheory.CuspGeo.hform_eq_dot {K : Type} [Field K] [StarRing K] {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (x y : Fin n → K) : Formalism.UG.hform (starRingEnd K) J x y = star x ⬝ᵥ (J *ᵥ y) := by sorry
