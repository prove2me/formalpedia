-- Prove2me | Theorems.hex_3a.hex_59.Thm_GlobalTheory_InertVacLag_vac_not_mem_augAt
-- name    : GlobalTheory.InertVacLag.vac_not_mem_augAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:25.23293+00:00
-- url     : https://prove2.me/theorems/3a59c4ac-8144-5be9-8cab-fc78db8953de
-- title:
--   Inert Vac Lag: vac not mem aug At
-- statement:
--   The Inert Vac Lag construction uses the vac not mem aug At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilVacuumNotMemAugmentationInertPlace.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilVacuumNotMemAugmentationInertPlace.lean#L14-L26

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_85.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLagrangianInvariantFormInertVacuumStatement
import Definitions.hex_11.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOfHeisInv
import Definitions.hex_22.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumNotMemAugmentationInertPlace
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertVacLag

theorem GlobalTheory.InertVacLag.vac_not_mem_augAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → v ∉ X.T →
    G.M'.vac v ∉ augAt om' v := by sorry
