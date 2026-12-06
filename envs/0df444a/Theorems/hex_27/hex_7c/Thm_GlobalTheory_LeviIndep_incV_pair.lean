-- Prove2me | Theorems.hex_27.hex_7c.Thm_GlobalTheory_LeviIndep_incV_pair
-- name    : GlobalTheory.LeviIndep.incV_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:55.147939+00:00
-- url     : https://prove2.me/theorems/277c683c-cbf1-5960-b334-698687857be5
-- title:
--   Levi Indep: inc V pair
-- statement:
--   The Levi Indep construction uses the inc V pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementFormRestrict.lean#L22-L25

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementFormRestrict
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviIndep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviIndep.incV_pair (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v z : Fin n → E) :
    incV F v ⬝ᵥ (fun i => inclR (F := F) (AF F) ((J *ᵥ fun j => σ (z j)) i)) =
      inclR (F := F) (AF F) (form σ J v z) := by sorry
