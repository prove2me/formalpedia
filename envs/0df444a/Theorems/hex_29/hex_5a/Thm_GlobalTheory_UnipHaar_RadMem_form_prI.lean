-- Prove2me | Theorems.hex_29.hex_5a.Thm_GlobalTheory_UnipHaar_RadMem_form_prI
-- name    : GlobalTheory.UnipHaar.RadMem.form_prI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:15.775043+00:00
-- url     : https://prove2.me/theorems/295a8981-c07b-5ef1-b7ae-6ad1cf3f7faf
-- title:
--   Rad Mem: form pr I
-- statement:
--   The Rad Mem construction uses the form pr I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L61-L71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ : ℕ}

theorem GlobalTheory.UnipHaar.RadMem.form_prI (hσ : ∀ x, σ (σ x) = x) (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hA : H.IsAdapted σ B W W₁ i₀ i₁)
    (v : Fin n → E) : form σ W.J (prI σ W.J H *ᵥ v) H.x = 0 ∧ form σ W.J (prI σ W.J H *ᵥ v) H.y = 0 := by sorry
