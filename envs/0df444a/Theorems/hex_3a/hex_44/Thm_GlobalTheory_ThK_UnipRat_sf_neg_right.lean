-- Prove2me | Theorems.hex_3a.hex_44.Thm_GlobalTheory_ThK_UnipRat_sf_neg_right
-- name    : GlobalTheory.ThK.UnipRat.sf_neg_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:41.886492+00:00
-- url     : https://prove2.me/theorems/3a440b98-fd71-5bfb-bd36-2346157c6778
-- title:
--   Unip Rat: sf neg right
-- statement:
--   The Unip Rat construction uses the sf neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordSurj.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordSurj.lean#L28-L29

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_0c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipRat
open Matrix GlobalTheory.LeviLine
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.ThK.UnipRat.sf_neg_right (u v : Fin n → R) : sf c J u (-v) = -sf c J u v := by sorry
