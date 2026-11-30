-- Prove2me | Theorems.hex_47.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_geoFun_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RealGeo.geoFun_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:55.226272+00:00
-- url     : https://prove2.me/theorems/478e86e2-2f43-5872-8ca1-e32e479b1e3a
-- title:
--   Real Geo: geo Fun pow
-- statement:
--   The Real Geo construction uses the geo Fun pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerGeometricAgreement.lean#L63-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerGeometricAgreement.lean#L63-L84

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.RealGeo
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
omit [DecidableEq Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Top.RealGeo.geoFun_pow (M : RootModel Ψ N) (a : Option (Ψ × Fin N) → ℝ) :
    M.geoFun ((∑ o, C (a o) * X o) ^ dimFl Ψ N) =
      ∑ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
        (∏ j, a (w j)) * M.geoMono (∑ j, Finsupp.single (w j) 1) := by sorry
