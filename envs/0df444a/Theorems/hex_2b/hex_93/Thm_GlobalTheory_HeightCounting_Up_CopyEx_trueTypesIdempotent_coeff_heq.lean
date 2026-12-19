-- Prove2me | Theorems.hex_2b.hex_93.Thm_GlobalTheory_HeightCounting_Up_CopyEx_trueTypesIdempotent_coeff_heq
-- name    : GlobalTheory.HeightCounting.Up.CopyEx.trueTypesIdempotent_coeff_heq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:30:10.338303+00:00
-- url     : https://prove2.me/theorems/2b93269a-3636-552e-a77f-045e574581a8
-- title:
--   Copy Ex: true Types Idempotent coeff heq
-- statement:
--   The Copy Ex construction uses the true Types Idempotent coeff heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L278-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L278-L300

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.CopyEx
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem.Top

theorem GlobalTheory.HeightCounting.Up.CopyEx.trueTypesIdempotent_coeff_heq {R R' : Ranks} {H : Host R} {H' : Host R'} {r : Rows.Data R} {r' : Rows.Data R'} {N : NData R H r}
    {N' : NData R' H' r'} {A : NAut N} {A' : NAut N'} {T : NTypes A} {T' : NTypes A'} {P : Formalism.L2.Host.PiBar H}
    {P' : Formalism.L2.Host.PiBar H'} {W : Formalism.L2.Host.Omg H} {W' : Formalism.L2.Host.Omg H'} (hR : R = R') (hH : HEq H H') (hP : HEq P P')
    (hW : HEq W W') (h : TypesTrue T P W) (h' : TypesTrue T' P' W') (hG : N.PlG = N'.PlG) (hp : HEq A.plGw A'.plGw)
    (g : G0g N) (g' : G0g N') (hg : HEq g g') : T.e0.coeff g = T'.e0.coeff g' := by sorry
