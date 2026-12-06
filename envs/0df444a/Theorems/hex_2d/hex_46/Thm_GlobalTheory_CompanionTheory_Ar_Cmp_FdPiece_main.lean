-- Prove2me | Theorems.hex_2d.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_main
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:17:21.925109+00:00
-- url     : https://prove2.me/theorems/2d46b391-53e9-5602-ab7e-e21e11bcf686
-- title:
--   Fd Piece: main
-- statement:
--   The Fd Piece construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CcPreserving.lean#L156-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CcPreserving.lean#L156-L226

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N j e n : ℕ) (Ψ : Type) [Fintype Ψ] (S : AnSys e (Ψ × Fin N)) (X : Fin n → Data E N) (x0 : ∀ k, Frame (X k).Ψ N) (FF : ∀ k, Set (ReciprocityTheory.L2DbarEstimates.V (nd (X k)))) (lab : ∀ k, Ψ ≃ (X k).Ψ) (q : LowEnt Ψ N ≃ Fin e) (pr : ∀ k, Frame (X k).Ψ N → S.X), j ≤ N → (∀ k, (X k).p0 = N - j ∧ IsOrth (X k) (x0 k) ∧ IsFundSet (X k) (x0 k) (FF k)) → (∀ y : S.X, y ∈ S.open' ↔ ∃ k, ∃ x ∈ (X k).dom, pr k x = y) → (∀ k k', ∀ x ∈ (X k).dom, ∀ x' ∈ (X k').dom, pr k x = pr k' x' → k = k') → (∀ k (x x' : (X k).dom), pr k x.1 = pr k x'.1 ↔ ReciprocityTheory.ChartRestriction.G.AR.Inst.Rel (X k) x x') → (∀ k (x : Frame (X k).Ψ N), IsOrth (X k) x → ∀ z ∈ cellDom j q, (∃ W, z ∈ W ∧ W ⊆ cellDom j q ∧ IsParam S.A W fun z' => pr k (cpt (X k) x (WithLp.toLp 2 fun i => z' (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) ∧ ∀ p : Ψ × Fin N, ∃ G : (Fin e → ℂ) → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ z' in 𝓝 z, (S.potH p).φ (pr k (cpt (X k) x (WithLp.toLp 2 fun i => z (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) (pr k (cpt (X k) x (WithLp.toLp 2 fun i => z' (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) = stepPot N j p.2 (lowMat q z' p.1) + (G z').re) → ∃ U : PieceUnif S j n, ∀ k, U.vol k = muF (X k) (x0 k) (FF k) := by sorry
