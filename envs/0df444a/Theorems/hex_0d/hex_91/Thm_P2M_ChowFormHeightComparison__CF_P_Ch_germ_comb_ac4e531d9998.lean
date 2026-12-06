-- Prove2me | Theorems.hex_0d.hex_91.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_germ_comb_ac4e531d9998
-- name    : P2M_ChowFormHeightComparison__CF_P_Ch_germ_comb_ac4e531d9998
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:14:44.17+00:00
-- url     : https://prove2.me/theorems/0d917c93-3973-5a09-a08e-e430ef21a33c
-- title:
--   P2 M Chow Form Height Comparison  CF P Ch germ comb ac4e531d9998: P2 M Chow Form Height Comparison  CF P Ch germ comb ac4e531d9998
-- statement:
--   The P2 M Chow Form Height Comparison  CF P Ch germ comb ac4e531d9998 construction uses the P2 M Chow Form Height Comparison  CF P Ch germ comb ac4e531d9998 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L186-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L186-L195

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}

theorem P2M_ChowFormHeightComparison__CF_P_Ch_germ_comb_ac4e531d9998 (h : Ch p s k t) {u : Fin m → R} {su : B.Sec} (hu : IsComb p s u su) {z : Z}
    (hz : z ∈ nonzeroLocus (s k)) {i : B.ι} (hi : z ∈ B.U i) :
    (Z.presheaf.germ _ z hi).hom (su.f i) =
      (Z.presheaf.germ _ z hz).hom (eval₂Hom (algX p _) t (GroundTheory.Heights₂.Heights.linForm u)) *
        (Z.presheaf.germ _ z hi).hom ((s k).f i) := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«Ch».«germ_comb» := P2M_ChowFormHeightComparison__CF_P_Ch_germ_comb_ac4e531d9998
