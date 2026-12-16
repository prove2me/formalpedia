-- Prove2me | Theorems.hex_3d.hex_f9.Thm_GlobalTheory_LogKSDiv_Spread_spread_exact
-- name    : GlobalTheory.LogKSDiv.Spread.spread_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:43:02.742202+00:00
-- url     : https://prove2.me/theorems/3df94796-6d4b-50fb-9906-63cb88f73f20
-- title:
--   Spread: spread exact
-- statement:
--   The Spread construction uses the spread exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadGenericEigenFrameAffineOpen.lean#L57-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadGenericEigenFrameAffineOpen.lean#L57-L98

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadGenericEigenFrameAffineOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
set_option autoImplicit false
noncomputable section
open scoped Matrix
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.Spread

theorem GlobalTheory.LogKSDiv.Spread.spread_exact {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (P : Ideal R) [P.IsPrime]
    [IsLocalization.AtPrime L P] {n : ℕ} (B : Fin n → Fin n → L) (hB : IsUnit (Matrix.of fun i j => B j i).det)
    (Q : Fin n → Matrix (Fin n) (Fin n) R) (hQ : ∀ j, (Q j).map (algebraMap R L) *ᵥ B j = B j) :
    ∃ g ∈ P.primeCompl, ∃ (s : R) (B₀ : Fin n → Fin n → R), (∀ j, algebraMap R L ∘ B₀ j = algebraMap R L s • B j) ∧
      ∀ (S : Type) [CommRing S] (ψ : R →+* S), IsUnit (ψ g) → IsUnit (ψ s) ∧
        IsUnit (Matrix.of fun i j => ψ (B₀ j i)).det ∧ ∀ j, (Q j).map ψ *ᵥ (ψ ∘ B₀ j) = ψ ∘ B₀ j := by sorry
