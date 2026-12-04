-- Prove2me | Theorems.hex_45.hex_dd.Thm_GlobalTheory_TwLat_Unimod_selfDual_iff
-- name    : GlobalTheory.TwLat.Unimod.selfDual_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:30:03.332637+00:00
-- url     : https://prove2.me/theorems/45dd42e8-621a-518f-89e4-65fd3bcb0b45
-- title:
--   Unimod: self Dual iff
-- statement:
--   The Unimod construction uses the self Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L78-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L78-L155

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)

theorem GlobalTheory.TwLat.Unimod.selfDual_iff {m : ℕ} (β : B.A) (v : Fin m → B.A) (hv : ∀ z, ∃ d : Fin m → K.E, z = ∑ k, d k • v k)
    (hH : IsUnit (Matrix.of fun j k => B.herm β (v j) (v k)).det) :
    ((∀ j k, (Matrix.of fun j k => B.herm β (v j) (v k)) j k ∈ (algebraMap K.O K.E).range) ∧
      (∀ j k, (Matrix.of fun j k => B.herm β (v j) (v k))⁻¹ j k ∈ (algebraMap K.O K.E).range)) ↔
    ∀ z, z ∈ Submodule.span K.O (Set.range v) ↔
      ∀ y ∈ Submodule.span K.O (Set.range v), B.herm β y z ∈ (algebraMap K.O K.E).range := by sorry
