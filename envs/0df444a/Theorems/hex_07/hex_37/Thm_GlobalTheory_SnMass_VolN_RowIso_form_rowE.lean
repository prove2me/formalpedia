-- Prove2me | Theorems.hex_07.hex_37.Thm_GlobalTheory_SnMass_VolN_RowIso_form_rowE
-- name    : GlobalTheory.SnMass.VolN.RowIso.form_rowE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:06.766968+00:00
-- url     : https://prove2.me/theorems/073777d2-2ff4-5f83-b5dd-5a95fe0e7b48
-- title:
--   Row Iso: form row E
-- statement:
--   The Row Iso construction uses the form row E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowEmbeddingMemIntegralOrthogonalGroup.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowEmbeddingMemIntegralOrthogonalGroup.lean#L85-L92

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowIso
variable {E : Type} [Field E] {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
  (hJ : ∀ i j, σ (J j i) = J i j) {e y : Fin n → E} {t : E} (he : form σ J e e = 0)
  (hye : form σ J y e = 0) (ht : form σ J y y + t + σ t = 0)
include hσ hJ he hye ht

theorem GlobalTheory.SnMass.VolN.RowIso.form_rowE (x x' : Fin n → E) :
    form σ J (rowE σ J e y t *ᵥ x) (rowE σ J e y t *ᵥ x') = form σ J x x' := by sorry
