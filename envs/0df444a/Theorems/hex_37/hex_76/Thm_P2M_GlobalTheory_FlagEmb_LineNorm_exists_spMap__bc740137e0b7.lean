-- Prove2me | Theorems.hex_37.hex_76.Thm_P2M_GlobalTheory_FlagEmb_LineNorm_exists_spMap__bc740137e0b7
-- name    : P2M_GlobalTheory_FlagEmb_LineNorm_exists_spMap__bc740137e0b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:03:37.04337+00:00
-- url     : https://prove2.me/theorems/3776c46c-f8c7-5325-b2a0-b9491780f0f1
-- title:
--   P2 M Global Theory Flag Emb Line Norm exists sp Map  bc740137e0b7: P2 M Global Theory Flag Emb Line Norm exists sp Map  bc740137e0b7
-- statement:
--   The P2 M Global Theory Flag Emb Line Norm exists sp Map  bc740137e0b7 construction uses the P2 M Global Theory Flag Emb Line Norm exists sp Map  bc740137e0b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartValues.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartValues.lean#L15-L16

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantSpMapOfInjective
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Definitions.hex_fc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluing
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.LineNorm

theorem P2M_GlobalTheory_FlagEmb_LineNorm_exists_spMap__bc740137e0b7 {A B : Type} [CommRing A] [CommRing B] (f : Sp B ⟶ Sp A) : ∃ β : A →+* B, f = spMap β := by sorry

alias «GlobalTheory».«FlagEmb».«LineNorm».«exists_spMap'» := P2M_GlobalTheory_FlagEmb_LineNorm_exists_spMap__bc740137e0b7
