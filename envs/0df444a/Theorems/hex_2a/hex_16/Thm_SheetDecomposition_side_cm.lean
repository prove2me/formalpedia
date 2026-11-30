-- Prove2me | Theorems.hex_2a.hex_16.Thm_SheetDecomposition_side_cm
-- name    : SheetDecomposition.side_cm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:02.457142+00:00
-- url     : https://prove2.me/theorems/2a16c954-7f88-5efe-a0da-0b491b024501
-- title:
--   Sheet Decomposition: side cm
-- statement:
--   The Sheet Decomposition construction uses the side cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifSig.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifSig.lean#L82-L86

import Definitions.hex_d4.hex_3d.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefs
import Definitions.hex_75.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBound
import Definitions.hex_65.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEmbLabel
import Definitions.hex_54.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbCompInjective
import Definitions.hex_ad.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_Rt0NeZero
import Definitions.hex_12.hex_69.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifSig
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l}

theorem SheetDecomposition.side_cm (κ : c.F →+* ℂ) (sm : CMType H → CMType H ⊕ CMType H) (hs : sm = Sum.inr ∨ sm = Sum.inl) :
    IsCMFam fun τ => κ.comp (labelEmb c (sm τ)) := by sorry
