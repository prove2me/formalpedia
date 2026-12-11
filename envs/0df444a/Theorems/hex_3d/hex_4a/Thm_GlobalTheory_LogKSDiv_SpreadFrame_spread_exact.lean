-- Prove2me | Theorems.hex_3d.hex_4a.Thm_GlobalTheory_LogKSDiv_SpreadFrame_spread_exact
-- name    : GlobalTheory.LogKSDiv.SpreadFrame.spread_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:28:54.770036+00:00
-- url     : https://prove2.me/theorems/3d4a28c9-b62a-5ba2-8aab-673d937a9645
-- title:
--   Spread Frame: spread exact
-- statement:
--   The Spread Frame construction uses the spread exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadEigenFrameLieAlgebraToroidalComponen.lean#L31-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadEigenFrameLieAlgebraToroidalComponen.lean#L31-L111

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_5e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadEigenFrameLieAlgebraToroidalComponen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.SpreadFrame
open scoped Matrix

theorem GlobalTheory.LogKSDiv.SpreadFrame.spread_exact {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    {n N : ℕ} (B : Fin N → Fin n → L) (hu : ∀ v, ∃! a : Fin N → L, v = ∑ j, a j • B j)
    (P : Fin N → Matrix (Fin n) (Fin n) R) (hP : ∀ j, (P j).map (algebraMap R L) *ᵥ B j = B j) :
    ∃ g ∈ M, ∃ (s : R) (B₀ : Fin N → Fin n → R), (∀ j i, algebraMap R L (B₀ j i) = algebraMap R L s * B j i) ∧
      ∀ (S : Type) [CommRing S] (ψ : R →+* S), IsUnit (ψ g) → IsUnit (ψ s) ∧
        (∀ j, (P j).map ψ *ᵥ (ψ ∘ B₀ j) = ψ ∘ B₀ j) ∧ ∀ v, ∃! a : Fin N → S, v = ∑ j, a j • (ψ ∘ B₀ j) := by sorry
