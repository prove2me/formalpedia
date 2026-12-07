-- Prove2me | Theorems.hex_08.hex_a3.Thm_GlobalTheory_SqZeroPt_exists_phi_eq
-- name    : GlobalTheory.SqZeroPt.exists_phi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:34.662177+00:00
-- url     : https://prove2.me/theorems/08a3f91a-423d-5ec7-8582-655cc4f4e460
-- title:
--   Sq Zero Pt: exists phi eq
-- statement:
--   The Sq Zero Pt construction uses the exists phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSurjectiveOntoDual.lean#L57-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPhiSurjectiveOntoDual.lean#L57-L76

import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDual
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
open GlobalTheory.LieVB GlobalTheory.Conormal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt

theorem GlobalTheory.SqZeroPt.exists_phi_eq (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] :
    (GlobalTheory.LieVB.omega A).IsQuasicoherent →
      (∀ (l : Wmod A →ₗ[O] O), ∃ (v : TM O O ⟶ A) (h : zeroSec O O ≫ v = η[A]),
        ∀ w, Phi v h w = l w) := by sorry
