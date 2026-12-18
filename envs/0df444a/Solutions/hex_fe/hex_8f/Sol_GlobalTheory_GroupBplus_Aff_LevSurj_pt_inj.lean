-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.LevSurj.pt_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:24.144697+00:00
-- url     : https://prove2.me/submissions/9c1d0e8c-5d85-4c74-aeef-3927eb54f797

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityCompat
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevSurj
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ} {A : Type} [CommRing A] [HopfAlgebra R A]
namespace GlobalTheory.GroupBplus.Aff.LevSurj
theorem _root_.solution {K : Type} [Field K] [Algebra R K] {θ : TorsPt G N A} (hθ : IsLevel K θ) (B : Type) [CommRing B]
    [Algebra R B] : Function.Injective (θ.pt B) := by
  obtain ⟨V, hV⟩ := hθ.opn
  exact Set.injOn_univ.1 (hV B).injOn
end GlobalTheory.GroupBplus.Aff.LevSurj
