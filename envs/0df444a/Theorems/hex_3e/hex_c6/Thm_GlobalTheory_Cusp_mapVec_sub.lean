-- Prove2me | Theorems.hex_3e.hex_c6.Thm_GlobalTheory_Cusp_mapVec_sub
-- name    : GlobalTheory.Cusp.mapVec_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:15:03.888143+00:00
-- url     : https://prove2.me/theorems/3ec61324-9631-5945-aaf8-ba9b1e0f9265
-- title:
--   Cusp: map Vec sub
-- statement:
--   The Cusp construction uses the map Vec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L111-L112

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]
variable {R} {R' : Type} [CommRing R'] [Algebra F R']

theorem GlobalTheory.Cusp.mapVec_sub (φ : R →ₐ[F] R') (y z : Fin V.rank → R ⊗[F] E) :
    mapVec V φ (y - z) = mapVec V φ y - mapVec V φ z := by sorry
