-- Prove2me | Theorems.hex_07.hex_c9.Thm_GlobalTheory_Published_LeviCentreModel_detA_apply
-- name    : GlobalTheory.Published.LeviCentreModel.detA_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:21.670129+00:00
-- url     : https://prove2.me/theorems/07c9d00c-0dc6-5704-8603-2e9028780996
-- title:
--   Levi Centre Model: det A apply
-- statement:
--   The Levi Centre Model construction uses the det A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsInhabitant.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsInhabitant.lean#L32-L32

import Mathlib
import Definitions.hex_ea.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviCentreFiniteUnitary_d04836d40ee313eb
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValEq
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_24.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsInhabitant_47cb655a117960e3
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LeviCentreModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.Published.LeviCentreModel.detA_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (g : UA σ J) : detA J g = (mat g).det := by sorry
