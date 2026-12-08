-- Prove2me | Theorems.hex_2e.hex_5c.Thm_P2M_PositivityTheory_ThKG_Loc_Iwa_mem_latW_iff__bd36bed2e709
-- name    : P2M_PositivityTheory_ThKG_Loc_Iwa_mem_latW_iff__bd36bed2e709
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:49:28.843411+00:00
-- url     : https://prove2.me/theorems/2e5c4fc8-be90-500a-87a7-604909d330b4
-- title:
--   P2 M Positivity Theory Th KG Loc Iwa mem lat W iff  bd36bed2e709: P2 M Positivity Theory Th KG Loc Iwa mem lat W iff  bd36bed2e709
-- statement:
--   The P2 M Positivity Theory Th KG Loc Iwa mem lat W iff  bd36bed2e709 construction uses the P2 M Positivity Theory Th KG Loc Iwa mem lat W iff  bd36bed2e709 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLatWIff.lean#L58-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLatWIff.lean#L58-L89

import Definitions.hex_b0.hex_8d.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLineStab
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}

theorem P2M_PositivityTheory_ThKG_Loc_Iwa_mem_latW_iff__bd36bed2e709 (W : Spc F E n) (y : Fin n → AE F E) :
    y ∈ latW W v ↔ At (evFin F v) y ∧ (fun i => compFin F E v (y i)) ∈ latLoc F W.L v := by sorry

alias «PositivityTheory».«ThKG».«Loc».«Iwa».«mem_latW_iff'» := P2M_PositivityTheory_ThKG_Loc_Iwa_mem_latW_iff__bd36bed2e709
