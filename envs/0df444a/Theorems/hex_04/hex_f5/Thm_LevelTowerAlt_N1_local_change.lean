-- Prove2me | Theorems.hex_04.hex_f5.Thm_LevelTowerAlt_N1_local_change
-- name    : LevelTowerAlt.N1.local_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:52:49.995568+00:00
-- url     : https://prove2.me/theorems/04f56ac6-e751-5aa2-82a3-6a42692a88bb
-- title:
--   N1: local change
-- statement:
--   The N1 construction uses the local change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/DetLatticeTensorIsDegOnMuTwDeg.lean#L92-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/DetLatticeTensorIsDegOnMuTwDeg.lean#L92-L140

import Mathlib
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Definitions.hex_d2.hex_9a.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ComponentDataHeightIdentity
import Definitions.hex_ae.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeSecond
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_81.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumLatticeWedgeComapStatement
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Definitions.hex_0c.hex_7f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DetLatticeTensorIsDegOnMuTwDeg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open LevelTowerAlt.N1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}

theorem LevelTowerAlt.N1.local_change (Or : CptOrigin Y S₀ Dc Hd) (B : ℕ) (hpr : ∀ p ∈ S₀ ∪ Dc.SB B, p.Prime)
    (hvb : ∀ s, (Or.𝔐.VS (S₀ ∪ Dc.SB B) s).IsVB (labelRk D s) (Or.𝔐.Vgen s))
    {q : Cpt Or.𝔐.ξ} {ch : ∀ k, J k} (hq : InChart Or.𝔐.ξ (segreCoord Dc.y) ch q)
    {s' : CMType H → Fin (Dc.N - Dc.j) → Or.𝔐.Li} (hs' : ∀ τ, (Or.𝔐.V (Or.sm τ)).IsFrameAt (s' τ) q) :
    ∃ (b : CMType H → Fin (Dc.N - Dc.j) → Or.𝔐.Li)
      (A : CMType H → Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) Ω),
      (∀ τ, (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)).IsFrameAt (b τ) q) ∧ (∀ τ k, b τ k = ∑ k', A τ k' k • s' τ k') ∧
      unitAt Or.𝔐.ξ q ((∏ τ, (A τ).det) / ∏ p ∈ Dc.SB B,
        (MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p) * chartMono Dc.y ch (-Dc.vdeg p))) := by sorry
