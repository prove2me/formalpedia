-- Prove2me | Theorems.hex_21.hex_d0.Thm_GlobalTheory_HolFrameLift_inv_mul_mixCol
-- name    : GlobalTheory.HolFrameLift.inv_mul_mixCol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:03:04.32168+00:00
-- url     : https://prove2.me/theorems/21d0dfd8-18ab-5d40-9c04-ac89e26bdd86
-- title:
--   Hol Frame Lift: inv mul mix Col
-- statement:
--   The Hol Frame Lift construction uses the inv mul mix Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFramesSamePeriodCoordinates.lean#L29-L33

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolFrameLift
open ReciprocityTheory.ChartRestriction.G.FD
variable {r : ℕ} (p : Fin r → Prop) [DecidablePred p]
variable {A P : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.HolFrameLift.inv_mul_mixCol (hA : A.det ≠ 0) {j : Fin r} (hj : p j) (i : Fin r) :
    (A⁻¹ * mixCol p A P) i j = (1 : Matrix (Fin r) (Fin r) ℂ) i j := by sorry
