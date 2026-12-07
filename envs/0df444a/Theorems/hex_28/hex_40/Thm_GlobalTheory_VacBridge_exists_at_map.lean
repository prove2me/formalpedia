-- Prove2me | Theorems.hex_28.hex_40.Thm_GlobalTheory_VacBridge_exists_at_map
-- name    : GlobalTheory.VacBridge.exists_at_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:32.642331+00:00
-- url     : https://prove2.me/theorems/2840ec94-5bfe-579f-84ce-f64aabffbac4
-- title:
--   Vac Bridge: exists at map
-- statement:
--   The Vac Bridge construction uses the exists at map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L168-L177

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {α β : Type}
variable (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w)
include hcm

theorem GlobalTheory.VacBridge.exists_at_map (M : InfinitePlace F → Matrix α β ℂ) :
    ∃ u : Matrix α β (AE F E), At (evI F) u ∧ ∀ w, u.map (piInf (τ w)) = M w := by sorry
