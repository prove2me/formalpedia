-- Prove2me | Theorems.hex_18.hex_b9.Thm_GlobalTheory_FinPtsSep_fin_cosets_away_sep
-- name    : GlobalTheory.FinPtsSep.fin_cosets_away_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:04:00.633484+00:00
-- url     : https://prove2.me/theorems/18b988c0-2a62-5534-89d1-e2c1d19e84a2
-- title:
--   Fin Pts Sep: fin cosets away sep
-- statement:
--   The Fin Pts Sep construction uses the fin cosets away sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L16-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L16-L89

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassNumberCentraliserTorusSeparableStatement
import Definitions.hex_ee.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCosetsAndFixedPoints
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FinPtsSep
open scoped Pointwise
open IsDedekindDomain GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.AwayIrr

theorem GlobalTheory.FinPtsSep.fin_cosets_away_sep : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → ∀ (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t) (y₀ : grp G β), (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).Separable → (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).natDegree = G.n → ∃ R : Finset G.GAf, ∀ h : G.GAf, f (h⁻¹ * toAfF G β x t hx y₀ * h) ≠ 0 → ∃ c : G.GAf, c * toAfF G β x t hx y₀ = toAfF G β x t hx y₀ * c ∧ ∃ r ∈ R, ∃ k ∈ L.K.toSubgroup, h = c * r * k := by sorry
