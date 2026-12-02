-- Prove2me | Theorems.hex_03.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_geoMono_word
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RealGeo.geoMono_word
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:02.669244+00:00
-- url     : https://prove2.me/theorems/03f06e50-a128-5734-8533-749dc401e448
-- title:
--   Real Geo: geo Mono word
-- statement:
--   The Real Geo construction uses the geo Mono word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerGeometricAgreement.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerGeometricAgreement.lean#L29-L59

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
import Theorems.hex_3c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_geoMono_word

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

theorem GlobalTheory.CompanionTheory.Ar.Top.RealGeo.geoMono_word (hI : PB.Inputs) (M : RootModel Ψ N) {J : Ideal (MRing M.ι)}
    (R : AnLogRes M.P J (dimFl Ψ N)) (w : Fin (dimFl Ψ N) → Option (Ψ × Fin N)) :
    M.geoMono (∑ j, Finsupp.single (w j) 1) =
      mInt R.A (fun j => potOf R (M.line 1 (w j))) (fun _ => 1) /
        ((M.δ : ℝ) * (M.kA : ℝ) ^ (∑ j, Finsupp.single (w j) (1 : ℕ)) none) := by sorry
