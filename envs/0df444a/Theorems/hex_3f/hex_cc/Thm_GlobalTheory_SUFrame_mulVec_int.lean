-- Prove2me | Theorems.hex_3f.hex_cc.Thm_GlobalTheory_SUFrame_mulVec_int
-- name    : GlobalTheory.SUFrame.mulVec_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:16.019143+00:00
-- url     : https://prove2.me/theorems/3fcc2d69-10e0-5c96-987f-6db6b8de1a2d
-- title:
--   SUFrame: mul Vec int
-- statement:
--   The SUFrame construction uses the mul Vec int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGoodFormAtPrime.lean#L105-L106

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUFrame
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.SUFrame.mulVec_int (S : Subring A) (M : Matrix n n A) (hM : ∀ i j, M i j ∈ S) (w : n → A) (hw : ∀ i, w i ∈ S) :
    ∀ i, (M *ᵥ w) i ∈ S := by sorry
