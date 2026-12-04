-- Prove2me | Theorems.hex_3b.hex_b0.Thm_GlobalTheory_AdaptedPlaneIdeal_val_le_one
-- name    : GlobalTheory.AdaptedPlaneIdeal.val_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:23:45.942263+00:00
-- url     : https://prove2.me/theorems/3bb05a92-26de-517c-abf0-60a141fe038d
-- title:
--   Adapted Plane Ideal: val le one
-- statement:
--   The Adapted Plane Ideal construction uses the val le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneHermitianIdealCoprime.lean#L100-L109

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
open GlobalTheory GlobalTheory.AdaptedPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdaptedPlaneIdeal.val_le_one (τ : E →ₐ[F] Fv F v) {x₀ : Fin n → E}
    (hB : ∀ c : Fv F v, (c • fun i => τ (x₀ i)) ∈ splitLat τ L → c ∈ v.adicCompletionIntegers F)
    {s : E} (hs : s • x₀ ∈ L) : (splitPrime τ).valuation E s ≤ 1 := by sorry
