-- Prove2me | Theorems.hex_08.hex_8b.Thm_P2M_GlobalTheory_SmoothIwasawaNear_contDiff_exp__604184427c6c
-- name    : P2M_GlobalTheory_SmoothIwasawaNear_contDiff_exp__604184427c6c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:22:18.224151+00:00
-- url     : https://prove2.me/theorems/088b6717-b733-5a52-92d6-653a686b3b30
-- title:
--   P2 M Global Theory Smooth Iwasawa Near cont Diff exp  604184427c6c: P2 M Global Theory Smooth Iwasawa Near cont Diff exp  604184427c6c
-- statement:
--   The P2 M Global Theory Smooth Iwasawa Near cont Diff exp  604184427c6c construction uses the P2 M Global Theory Smooth Iwasawa Near cont Diff exp  604184427c6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IwasawaDecompositionSmoothNearOne.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IwasawaDecompositionSmoothNearOne.lean#L45-L47

import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped Matrix.Norms.Operator
noncomputable section
open GlobalTheory GlobalTheory.SmoothIwasawaNear
variable (E : Type) [Field E] [NumberField E] {c N : ℕ} {n : Fin c → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N)

theorem P2M_GlobalTheory_SmoothIwasawaNear_contDiff_exp__604184427c6c {k : WithTop ℕ∞} :
    ContDiff ℝ k (NormedSpace.exp : Matrix (Fin N) (Fin N) (Cinf E) → Matrix (Fin N) (Fin N) (Cinf E)) := by sorry

alias «GlobalTheory».«SmoothIwasawaNear».«contDiff_exp'» := P2M_GlobalTheory_SmoothIwasawaNear_contDiff_exp__604184427c6c
