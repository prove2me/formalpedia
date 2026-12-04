-- Prove2me | Theorems.hex_07.hex_49.Thm_GlobalTheory_PlaceOrbit_exists_completion_equiv
-- name    : GlobalTheory.PlaceOrbit.exists_completion_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:53:52.094425+00:00
-- url     : https://prove2.me/theorems/0749505a-256f-5fb4-a8da-6bd1f8e97fe3
-- title:
--   Place Orbit: exists completion equiv
-- statement:
--   The Place Orbit construction uses the exists completion equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompletionEquiv.lean#L61-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompletionEquiv.lean#L61-L119

import Mathlib
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
variable {F : Type} [Field F] [NumberField F] {p n : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.PlaceOrbit.exists_completion_equiv {v : HeightOneSpectrum (𝓞 F)} {i : F →+* Qn p n} (h : Good v i) :
    ∃ e : Qn p n ≃+* v.adicCompletion F, (∀ x : F, e (i x) = algebraMap F _ x) ∧
      ∀ y, y ∈ Set.range (algebraMap (Wn p n) (Qn p n)) ↔ e y ∈ v.adicCompletionIntegers F := by sorry
