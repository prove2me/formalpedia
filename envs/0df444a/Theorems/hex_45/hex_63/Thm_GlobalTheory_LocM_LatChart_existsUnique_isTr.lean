-- Prove2me | Theorems.hex_45.hex_63.Thm_GlobalTheory_LocM_LatChart_existsUnique_isTr
-- name    : GlobalTheory.LocM.LatChart.existsUnique_isTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:25:17.676026+00:00
-- url     : https://prove2.me/theorems/4563f1d1-002a-50f2-a7b3-28983a384477
-- title:
--   Lat Chart: exists Unique is Tr
-- statement:
--   The Lat Chart construction uses the exists Unique is Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagAtOfFlagAt.lean#L198-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagAtOfFlagAt.lean#L198-L215

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulEqOneOfSubst
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatChart

theorem GlobalTheory.LocM.LatChart.existsUnique_isTr : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits →
    ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z B : Mdl Y i₀) (L : Lat B), (∀ σ, Z.ty σ = Finset.range (Dw.mult σ + 1)) →
    ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ), ∃! a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val := by sorry
