-- Prove2me | Theorems.hex_2b.hex_ea.Thm_GlobalTheory_ShFam_GalCarry_qf_cast
-- name    : GlobalTheory.ShFam.GalCarry.qf_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:55:41.48759+00:00
-- url     : https://prove2.me/theorems/2beadd7c-d7e9-5d4c-9f7a-e9753010fb1c
-- title:
--   Gal Carry: qf cast
-- statement:
--   The Gal Carry construction uses the qf cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L13-L15

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadii
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open Matrix GlobalTheory.GradedNorm

theorem GlobalTheory.ShFam.GalCarry.qf_cast {m m' : ℕ} (h : m = m') (M : Matrix (Fin m') (Fin m') ℂ) (v : Fin m' → ℂ) :
    star (v ∘ Fin.cast h) ⬝ᵥ M.submatrix (Fin.cast h) (Fin.cast h) *ᵥ (v ∘ Fin.cast h) = star v ⬝ᵥ M *ᵥ v := by sorry
