-- Prove2me | Theorems.hex_48.hex_bb.Thm_Formalism_L2_SG_Pf_RegroupPf_reindex_tsum
-- name    : Formalism.L2.SG.Pf.RegroupPf.reindex_tsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:46:58.622801+00:00
-- url     : https://prove2.me/theorems/48bb66cb-dfa3-5738-9dd2-104e5f2229a8
-- title:
--   Regroup Pf: reindex tsum
-- statement:
--   The Regroup Pf construction uses the reindex tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPf.lean#L218-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPf.lean#L218-L249

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
variable {G : Type*} [Group G] {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

theorem Formalism.L2.SG.Pf.RegroupPf.reindex_tsum (Γ S : Subgroup G) (D : Set G) (hD : Formalism.L2.SG.FoldBound.IsRightTransversal Γ S D)
    {I : Type*} (p : I → G) (hp : ∀ i, p i ∈ Γ) (hinj : ∀ i j, (p i)⁻¹ * p j ∈ S → i = j)
    (F : G → M) (hF : ∀ s ∈ S, ∀ γ, F (s * γ) = F γ) (hcov : ∀ γ ∈ Γ, F γ ≠ 0 → ∃ i, γ * p i ∈ S) :
    ∑' δ : D, F δ = ∑' i, F (p i)⁻¹ := by sorry
