-- Prove2me | Theorems.hex_06.hex_b7.Thm_GlobalTheory_OrbitNfac_nfac_bound
-- name    : GlobalTheory.OrbitNfac.nfac_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:09:16.163865+00:00
-- url     : https://prove2.me/theorems/06b7c06d-e41f-5d58-b8cf-8d9ba0552505
-- title:
--   Orbit Nfac: nfac bound
-- statement:
--   The Orbit Nfac construction uses the nfac bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFrameLimitsOfOrbit.lean#L180-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFrameLimitsOfOrbit.lean#L180-L206

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_af.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlaneStatement
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_72.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ProdCastLESucc
import Definitions.hex_0c.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_BotMulVecExt
import Definitions.hex_88.hex_33.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifFrDet
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt hermC bchar)
open scoped Matrix
open GlobalTheory GlobalTheory.OrbitNfac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (X : Data E N)

theorem GlobalTheory.OrbitNfac.nfac_bound {x b : Frame X.Ψ N} (hx : x ∈ X.dom) (hb : b ∈ Bor X.Ψ N) (ho : X.IsOrtho (rmul x b))
    (la : Wt X.Ψ N) (hla : ∀ τ (j : Fin N), (X.p0 ≤ j → 0 ≤ la τ j) ∧ ((j : ℕ) < X.p0 → la τ j ≤ 0)) {R : ℝ}
    (h1 : ∀ τ (i : Fin N), X.p0 ≤ i → ‖b τ i i‖⁻¹ ≤ R) (h2 : ∀ τ (i : Fin N), (i : ℕ) < X.p0 → ‖b τ i i‖ ≤ R) :
    0 < X.nfac la x ∧ (X.nfac la x)⁻¹ ≤ R ^ (∑ τ, ∑ i, (la τ i).natAbs) := by sorry
