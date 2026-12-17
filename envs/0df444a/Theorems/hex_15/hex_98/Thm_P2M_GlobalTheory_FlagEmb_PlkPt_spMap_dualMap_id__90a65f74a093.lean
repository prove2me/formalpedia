-- Prove2me | Theorems.hex_15.hex_98.Thm_P2M_GlobalTheory_FlagEmb_PlkPt_spMap_dualMap_id__90a65f74a093
-- name    : P2M_GlobalTheory_FlagEmb_PlkPt_spMap_dualMap_id__90a65f74a093
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:16:49.667368+00:00
-- url     : https://prove2.me/theorems/159887c7-6ef7-52bc-88a1-b09d6d17cf0d
-- title:
--   P2 M Global Theory Flag Emb Plk Pt sp Map dual Map id  90a65f74a093: P2 M Global Theory Flag Emb Plk Pt sp Map dual Map id  90a65f74a093
-- statement:
--   The P2 M Global Theory Flag Emb Plk Pt sp Map dual Map id  90a65f74a093 construction uses the P2 M Global Theory Flag Emb Plk Pt sp Map dual Map id  90a65f74a093 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartGluing.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartGluing.lean#L29-L34

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluing
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.PlkPt

theorem P2M_GlobalTheory_FlagEmb_PlkPt_spMap_dualMap_id__90a65f74a093 (R : Type) [CommRing R] : spMap (dualMap (RingHom.id R)) = 𝟙 _ := by sorry

alias «GlobalTheory».«FlagEmb».«PlkPt».«spMap_dualMap_id'» := P2M_GlobalTheory_FlagEmb_PlkPt_spMap_dualMap_id__90a65f74a093
