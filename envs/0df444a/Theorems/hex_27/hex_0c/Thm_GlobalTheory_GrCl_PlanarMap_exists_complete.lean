-- Prove2me | Theorems.hex_27.hex_0c.Thm_GlobalTheory_GrCl_PlanarMap_exists_complete
-- name    : GlobalTheory.GrCl.PlanarMap.exists_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:59:27.041476+00:00
-- url     : https://prove2.me/theorems/270c7b64-02fa-5ca9-b29c-dc1c7f0cbf90
-- title:
--   Planar Map: exists complete
-- statement:
--   The Planar Map construction uses the exists complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlanarOfDenseCarriers.lean#L71-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlanarOfDenseCarriers.lean#L71-L135

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsOfClosureInProjectiveSpace
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriers
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.PlanarMap
open GlobalTheory.FlagEmb (plE)
variable {N k : ℕ}

theorem GlobalTheory.GrCl.PlanarMap.exists_complete {R κ : Type} [CommRing R] [Field κ] (ρ : R →+* κ) {n : ℕ} (hk : k ≤ n) (η D : Fin k → Fin n → R)
    (hD : ∀ l l', ∑ j, D l' j * η l j = if l = l' then 1 else 0) :
    ∃ B : Matrix (Fin n) (Fin n) R, (∀ l j, B j (Fin.castLE hk l) = η l j) ∧ ρ B.det ≠ 0 := by sorry
