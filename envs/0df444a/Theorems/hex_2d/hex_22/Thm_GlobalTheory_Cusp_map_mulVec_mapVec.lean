-- Prove2me | Theorems.hex_2d.hex_22.Thm_GlobalTheory_Cusp_map_mulVec_mapVec
-- name    : GlobalTheory.Cusp.map_mulVec_mapVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:15:02.303253+00:00
-- url     : https://prove2.me/theorems/2d223a68-f46f-5f6b-b756-bd7a69c87c74
-- title:
--   Cusp: map mul Vec map Vec
-- statement:
--   The Cusp construction uses the map mul Vec map Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L114-L120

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

theorem GlobalTheory.Cusp.map_mulVec_mapVec (φ : R →ₐ[F] R') (T : Matrix (Fin V.rank) (Fin V.rank) E) (y : Fin V.rank → R ⊗[F] E) :
    T.map (inclR (F := F) R') *ᵥ mapVec V φ y = mapVec V φ (T.map (inclR (F := F) R) *ᵥ y) := by sorry
