-- Prove2me | Theorems.hex_04.hex_12.Thm_GlobalTheory_ThK_UnipRat_eich_neg_mul
-- name    : GlobalTheory.ThK.UnipRat.eich_neg_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:29.338211+00:00
-- url     : https://prove2.me/theorems/0412bc19-1877-5eda-8e29-b49a98cca0eb
-- title:
--   Unip Rat: eich neg mul
-- statement:
--   The Unip Rat construction uses the eich neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordSurj.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordSurj.lean#L36-L45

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
variable {c J}

theorem GlobalTheory.ThK.UnipRat.eich_neg_mul {x w : Fin n → R} {k : R} (hxx : sf c J x x = 0) (hxw : sf c J x w = 0) (hwx : sf c J w x = 0)
    (hk : 2 * k + sf c J w w = 0) (w' : Fin n → R) (hw' : w' = -w) :
    eich c J x w' k * eich c J x w k = 1 := by sorry
