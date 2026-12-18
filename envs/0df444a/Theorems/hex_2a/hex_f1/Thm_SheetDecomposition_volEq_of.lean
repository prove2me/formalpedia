-- Prove2me | Theorems.hex_2a.hex_f1.Thm_SheetDecomposition_volEq_of
-- name    : SheetDecomposition.volEq_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:59.580951+00:00
-- url     : https://prove2.me/theorems/2af157da-b859-5317-8763-b24ae615dedd
-- title:
--   Sheet Decomposition: vol Eq of
-- statement:
--   The Sheet Decomposition construction uses the vol Eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/VolEqOf.lean#L57-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/VolEqOf.lean#L57-L97

import Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
import Definitions.hex_da.hex_fa.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifEx2
import Definitions.hex_6b.hex_e1.Def_Development_WeilBound_CoreStatements_VolumeEquality_SheetPiecesComponent
import Definitions.hex_6f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSetStatement
import Definitions.hex_cb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGenericBoundStatement
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilSt
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_01.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatementStatement
import Definitions.hex_f6.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_VolEqOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp

theorem SheetDecomposition.volEq_of (h1 : HolNull) (h2 : ChartMeets) (h3 : RootBranches) (h4 : CoverRoots) (h5 : LocInj) (h6 : BaseUnifEx2)
    (h7 : OnePiece) (h8 : BallVolEq) (h9 : DegPush) : Cmp.CmpSt → Top.Given →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H)
      (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F))
      [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (D.p + D.q)) (o : Top.GoodOrigin Y T) (II : IntersectionSystem),
      Top.IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.q → 3 * D.q + 1 ≤ D.p + D.q → T.VolEq := by sorry
