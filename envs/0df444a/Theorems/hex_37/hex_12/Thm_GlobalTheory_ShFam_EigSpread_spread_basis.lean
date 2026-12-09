-- Prove2me | Theorems.hex_37.hex_12.Thm_GlobalTheory_ShFam_EigSpread_spread_basis
-- name    : GlobalTheory.ShFam.EigSpread.spread_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:20:46.552485+00:00
-- url     : https://prove2.me/theorems/3712be12-fa35-52ac-bf03-42547ef7d72b
-- title:
--   Eig Spread: spread basis
-- statement:
--   The Eig Spread construction uses the spread basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineStableLieEigenspaceFrame.lean#L21-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineStableLieEigenspaceFrame.lean#L21-L95

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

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
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.EigSpread
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open scoped CategoryTheory.Obj Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap eigLat IsUnivChart scaleD sp)
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ShFam.EigSpread.spread_basis {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    {n m : ℕ} (P : Matrix (Fin n) (Fin n) R) (B : Fin m → Fin n → L)
    (hB : ∀ j, P.map (algebraMap R L) *ᵥ B j = B j)
    (hu : ∀ v, ∃! a : Fin m → L, P.map (algebraMap R L) *ᵥ v = ∑ j, a j • B j) :
    ∃ g ∈ M, ∃ B₀ : Fin m → Fin n → R, ∀ (S : Type) [CommRing S] (ψ : R →+* S), IsUnit (ψ g) →
      (∀ j, P.map ψ *ᵥ (ψ ∘ B₀ j) = ψ ∘ B₀ j) ∧
        ∀ v, P.map ψ *ᵥ v = v → ∃! a : Fin m → S, v = ∑ j, a j • (ψ ∘ B₀ j) := by sorry
