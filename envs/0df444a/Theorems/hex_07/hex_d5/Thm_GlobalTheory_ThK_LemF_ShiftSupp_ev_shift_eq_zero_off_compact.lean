-- Prove2me | Theorems.hex_07.hex_d5.Thm_GlobalTheory_ThK_LemF_ShiftSupp_ev_shift_eq_zero_off_compact
-- name    : GlobalTheory.ThK.LemF.ShiftSupp.ev_shift_eq_zero_off_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:39.839479+00:00
-- url     : https://prove2.me/theorems/07d520a0-b2b0-535c-983c-b125fc815130
-- title:
--   Shift Supp: ev shift eq zero off compact
-- statement:
--   The Shift Supp construction uses the ev shift eq zero off compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartPlace.lean#L116-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartPlace.lean#L116-L143

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_61.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstantStatement
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZeroStatement
import Definitions.hex_f1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScalingStatement
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompactStatement
import Definitions.hex_a4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.ShiftSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped GlobalTheory.VacAny
open GlobalTheory.VanishLoc GlobalTheory.LatVac

theorem GlobalTheory.ThK.LemF.ShiftSupp.ev_shift_eq_zero_off_compact : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om', IsTriple B G X om om' → ∀ (v : Pl F), ∀ ψ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
    ∃ C : Set (Fv F v ⊗[F] E), IsCompact C ∧ ∀ l ∈ idelesAt E (evFin F v),
      ((GlobalTheory.Doubling.unitFin F E v l : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∉ C →
        ev' v (locOp v (G.M'.co.rho B.ψ (partFin v (shiftB σ H H' l))) ψ) = 0 := by sorry
