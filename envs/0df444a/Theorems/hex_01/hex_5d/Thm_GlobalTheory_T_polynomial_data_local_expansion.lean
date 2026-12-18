-- Prove2me | Theorems.hex_01.hex_5d.Thm_GlobalTheory_T_polynomial_data_local_expansion
-- name    : GlobalTheory.T.polynomial_data_local_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:10:02.649653+00:00
-- url     : https://prove2.me/theorems/015df214-0612-5139-bd8d-8b988a46e741
-- title:
--   T: polynomial data local expansion
-- statement:
--   The T construction uses the polynomial data local expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataLocalExpansionStatement.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataLocalExpansionStatement.lean#L8-L18

import Mathlib
import Definitions.hex_59.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansion
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_data_local_expansion : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.ThK.KP → IsTriple B G X om om' → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
    ∃ (m : ℕ) (φ : Fin m → (Fin a × Fin (a + a') → Fv F B.v₁) → ℂ)
      (L : Fin m → ((Fin a × Fin (a + a') → Fv F B.v₁) → ℂ) →ₗ[ℂ] (UA σ G.W.J → ℂ)),
      (∀ j, φ j ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁)) ∧ (∀ j, augAt om B.v₁ ≤ LinearMap.ker (L j)) ∧
      (∀ j, ∀ h ∈ UAt σ G.W (evFin F B.v₁), ∀ ψ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁),
        ∀ ψ₁ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁), Acts (evFin F B.v₁) (om (1, h)) ψ ψ₁ →
          ∀ y, L j ψ₁ y = L j ψ (y * h)) ∧
      G.M.I om Φ = ∑ j, L j (φ j) := by sorry
