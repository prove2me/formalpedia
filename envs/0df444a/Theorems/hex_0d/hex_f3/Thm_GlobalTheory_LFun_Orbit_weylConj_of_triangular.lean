-- Prove2me | Theorems.hex_0d.hex_f3.Thm_GlobalTheory_LFun_Orbit_weylConj_of_triangular
-- name    : GlobalTheory.LFun.Orbit.weylConj_of_triangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:03.194207+00:00
-- url     : https://prove2.me/theorems/0df3f7f0-9d24-5bcc-8a78-bd61a5ae8c5f
-- title:
--   Orbit: weyl Conj of triangular
-- statement:
--   The Orbit construction uses the weyl Conj of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeylConjugateOfUnitarySatakeDiagDoubleCosets.lean#L98-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeylConjugateOfUnitarySatakeDiagDoubleCosets.lean#L98-L128

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricFunctionInverseInvariant
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeylConjugateOfUnitarySatakeDiagDoubleCosets
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_17.hex_78.Thm_GlobalTheory_InertThetaCompare_mono_injective
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Orbit
open GlobalTheory.InertThetaCompare (mono mono_injective)
open GlobalTheory.LGrp (WeylConjU)
variable {m : ℕ}

theorem GlobalTheory.LFun.Orbit.weylConj_of_triangular (H : (Fin m → ℤ) → ℕ) (c : (Fin m → ℤ) → (Fin m → ℤ) →₀ ℂ)
    (hinv : ∀ d, Dom d → ∀ w γ, ev (c d) (act w γ) = ev (c d) γ) (hself : ∀ d, Dom d → c d d ≠ 0)
    (htri : ∀ d a, Dom d → Dom a → c d a ≠ 0 → a = d ∨ H a < H d) {α β : Fin m → ℂˣ}
    (h : ∀ d, Dom d → ev (c d) α = ev (c d) β) : WeylConjU α β := by sorry
