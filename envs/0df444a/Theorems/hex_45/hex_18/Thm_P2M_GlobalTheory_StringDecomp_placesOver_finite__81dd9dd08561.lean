-- Prove2me | Theorems.hex_45.hex_18.Thm_P2M_GlobalTheory_StringDecomp_placesOver_finite__81dd9dd08561
-- name    : P2M_GlobalTheory_StringDecomp_placesOver_finite__81dd9dd08561
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:11.167798+00:00
-- url     : https://prove2.me/theorems/4518b910-19b9-56bd-a6de-1b872fc225a1
-- title:
--   P2 M Global Theory String Decomp places Over finite  81dd9dd08561: P2 M Global Theory String Decomp places Over finite  81dd9dd08561
-- statement:
--   The P2 M Global Theory String Decomp places Over finite  81dd9dd08561 construction uses the P2 M Global Theory String Decomp places Over finite  81dd9dd08561 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L310-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L310-L318

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology

theorem P2M_GlobalTheory_StringDecomp_placesOver_finite__81dd9dd08561 (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by sorry

alias «GlobalTheory».«StringDecomp».«placesOver_finite'» := P2M_GlobalTheory_StringDecomp_placesOver_finite__81dd9dd08561
