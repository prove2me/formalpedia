-- Prove2me | Theorems.hex_2a.hex_af.Thm_P2M_GlobalTheory_HomFixOpen_gs_sum__9d4ccdea4221
-- name    : P2M_GlobalTheory_HomFixOpen_gs_sum__9d4ccdea4221
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:23.061538+00:00
-- url     : https://prove2.me/theorems/2aafb381-4d9f-5e6e-83c7-308079713311
-- title:
--   P2 M Global Theory Hom Fix Open gs sum  9d4ccdea4221: P2 M Global Theory Hom Fix Open gs sum  9d4ccdea4221
-- statement:
--   The P2 M Global Theory Hom Fix Open gs sum  9d4ccdea4221 construction uses the P2 M Global Theory Hom Fix Open gs sum  9d4ccdea4221 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGeneratingCombinationMatrixLocus.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGeneratingCombinationMatrixLocus.lean#L35-L37

import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGeneratingCombinationMatrixLocus
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixOpen
variable {A₀ X T : Scheme.{0}} {N : LB A₀} {mA mB : ℕ}

theorem P2M_GlobalTheory_HomFixOpen_gs_sum__9d4ccdea4221 {Y : Scheme.{0}} (f : X ⟶ Y) (z : X) (U : Y.Opens) (h : f z ∈ U) {n : ℕ} (b : Fin n → Γ(Y, U)) :
    gs f z U (∑ i, b i) = ∑ i, gs f z U (b i) := by sorry

alias «GlobalTheory».«HomFixOpen».«gs_sum'» := P2M_GlobalTheory_HomFixOpen_gs_sum__9d4ccdea4221
