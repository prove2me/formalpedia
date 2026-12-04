-- Prove2me | Theorems.hex_0c.hex_67.Thm_GlobalTheory_PerfdLat_OmegaProj_theta_mu
-- name    : GlobalTheory.PerfdLat.OmegaProj.theta_mu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:35.414083+00:00
-- url     : https://prove2.me/theorems/0c671a0b-8a24-510c-81aa-b4332c199c32
-- title:
--   Omega Proj: theta mu
-- statement:
--   The Omega Proj construction uses the theta mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L79-L82

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.PerfdLat.OmegaProj.theta_mu (S : CycPerfd p) : fontaineTheta S.R p (Sandwich.mu S.ε) = 0 := by sorry
