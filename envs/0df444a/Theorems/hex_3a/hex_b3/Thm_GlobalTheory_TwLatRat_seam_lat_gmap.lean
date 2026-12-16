-- Prove2me | Theorems.hex_3a.hex_b3.Thm_GlobalTheory_TwLatRat_seam_lat_gmap
-- name    : GlobalTheory.TwLatRat.seam_lat_gmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T17:08:24.516793+00:00
-- url     : https://prove2.me/theorems/3ab38883-56c7-5cf5-9f53-bdc82cf6d1e2
-- title:
--   Tw Lat Rat: seam lat gmap
-- statement:
--   The Tw Lat Rat construction uses the seam lat gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointLatticeMovedRationalIsometry.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointLatticeMovedRationalIsometry.lean#L12-L29

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointLatticeMovedRationalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwLatRat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwLatRat.seam_lat_gmap {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} (g : Sp X.E n ≃ₗ[X.E] Sp X.E n)
    (N : Submodule (𝓞 X.E) (Sp X.E n)) : s.lat (Formalism.HermitianLatticesTheory.gmap g N) = mvL (seamGL s g) (s.lat N) := by sorry
