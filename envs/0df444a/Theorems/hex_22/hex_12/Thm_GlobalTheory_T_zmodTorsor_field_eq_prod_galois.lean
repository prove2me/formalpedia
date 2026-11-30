-- Prove2me | Theorems.hex_22.hex_12.Thm_GlobalTheory_T_zmodTorsor_field_eq_prod_galois
-- name    : GlobalTheory.T.zmodTorsor_field_eq_prod_galois
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:29.815707+00:00
-- url     : https://prove2.me/theorems/2212bf2e-602e-5698-b8a7-88389e8692c9
-- title:
--   T: zmod Torsor field eq prod galois
-- statement:
--   The T construction uses the zmod Torsor field eq prod galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGaloisStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGaloisStatement.lean#L8-L14

import Mathlib
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_63.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.zmodTorsor_field_eq_prod_galois : ∀ (K M : Type) [Field K] [CommRing M] [Algebra K M] (q : ℕ)
    (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M)), 0 < q →
    GlobalTheory.KeyOriginCut.IsZTorsor K M q act →
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Type) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i)),
      (∀ i, FiniteDimensional K (L i)) ∧ (∀ i, IsGalois K (L i)) ∧
      (∀ i, Module.finrank K (L i) ∣ q) ∧ Nonempty (M ≃ₐ[K] ∀ i, L i) := by sorry
