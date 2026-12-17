-- Prove2me | Theorems.hex_3e.hex_24.Thm_GlobalTheory_LatChain_mul_cancel_mid
-- name    : GlobalTheory.LatChain.mul_cancel_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:32.239433+00:00
-- url     : https://prove2.me/theorems/3e24adb2-fa46-501e-a507-7eba635dbce2
-- title:
--   Lat Chain: mul cancel mid
-- statement:
--   The Lat Chain construction uses the mul cancel mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentOfCrossWithBoundedInverse.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentOfCrossWithBoundedInverse.lean#L19-L22

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverseStatement
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverse
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.mul_cancel_mid {C : Matrix (Fin N) (Fin N) K} (hC : IsUnit C.det) (A X Y B : Matrix (Fin N) (Fin N) K) :
    A * X * C * (C⁻¹ * Y * B) = A * (X * Y) * B := by sorry
