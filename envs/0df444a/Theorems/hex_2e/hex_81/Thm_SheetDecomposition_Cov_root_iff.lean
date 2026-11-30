-- Prove2me | Theorems.hex_2e.hex_81.Thm_SheetDecomposition_Cov_root_iff
-- name    : SheetDecomposition.Cov.root_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:09:38.700374+00:00
-- url     : https://prove2.me/theorems/2e815fc5-c4e9-5974-86e8-82a9c6b4bd93
-- title:
--   Cov: root iff
-- statement:
--   The Cov construction uses the root iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L106-L109

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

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
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}

theorem SheetDecomposition.Cov.root_iff {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) (ψ : R →+* ℂ) (x : ℂ) :
    (monicOf fun i => ψ (a i)).IsRoot x ↔ eval₂ ψ x (mon a) = 0 := by sorry
