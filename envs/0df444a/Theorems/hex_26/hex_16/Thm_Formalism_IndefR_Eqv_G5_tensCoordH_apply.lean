-- Prove2me | Theorems.hex_26.hex_16.Thm_Formalism_IndefR_Eqv_G5_tensCoordH_apply
-- name    : Formalism.IndefR.Eqv.G5.tensCoordH_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:46.951078+00:00
-- url     : https://prove2.me/theorems/26168e5f-5d0d-554a-a053-aace5357922b
-- title:
--   G5: tens Coord H apply
-- statement:
--   The G5 construction uses the tens Coord H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousTensMap.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousTensMap.lean#L26-L27

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]

theorem Formalism.IndefR.Eqv.G5.tensCoordH_apply (y : R ⊗[F] E) (k : Fin d) :
    tensCoordH b R y k = (Algebra.TensorProduct.basis R b).repr y k := by sorry
