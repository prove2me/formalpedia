-- Prove2me | Theorems.hex_09.hex_95.Thm_GlobalTheory_SplitCentral_scalar_comm
-- name    : GlobalTheory.SplitCentral.scalar_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:43:11.042625+00:00
-- url     : https://prove2.me/theorems/0995ac04-fc21-5d0f-b43f-ed05b9a832fa
-- title:
--   Split Central: scalar comm
-- statement:
--   The Split Central construction uses the scalar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L44-L46

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.scalar_comm {A : Type} [CommRing A] {n : ℕ} (u : A) (M : Matrix (Fin n) (Fin n) A) :
    (u • (1 : Matrix (Fin n) (Fin n) A)) * M = M * (u • (1 : Matrix (Fin n) (Fin n) A)) := by sorry
