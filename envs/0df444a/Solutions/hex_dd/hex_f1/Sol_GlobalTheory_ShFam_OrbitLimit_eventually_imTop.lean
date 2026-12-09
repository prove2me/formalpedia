-- Prove2me | solution 1 for GlobalTheory.ShFam.OrbitLimit.eventually_imTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:19.182622+00:00
-- url     : https://prove2.me/submissions/a219d912-acf0-4c10-9fec-5291216df01e

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually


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
namespace GlobalTheory.ShFam.OrbitLimit
theorem _root_.solution (T : ℝ) : ∀ᶠ w in imTop, T < w.im :=
  (tendsto_comap (f := Complex.im) (x := atTop)).eventually (eventually_gt_atTop T)
end GlobalTheory.ShFam.OrbitLimit
