-- Prove2me | Theorems.hex_10.hex_1b.Thm_GlobalTheory_ShFam_OrbitLimit_det_extend
-- name    : GlobalTheory.ShFam.OrbitLimit.det_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:44:09.817209+00:00
-- url     : https://prove2.me/theorems/101bfcf4-8e88-537d-a15c-7b9eebe9456c
-- title:
--   Orbit Limit: det extend
-- statement:
--   The Orbit Limit construction uses the det extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L189-L200

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit

theorem GlobalTheory.ShFam.OrbitLimit.det_extend {N p : ℕ} {hp : p ≤ N} {Y : Matrix (Fin N) (Fin p) ℂ} (h : IsGraph hp Y) : (extend Y).det = 1 := by sorry
