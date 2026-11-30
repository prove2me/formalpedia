-- Prove2me | Theorems.hex_2e.hex_a8.Thm_UpperTheory_V_CA_exists_multFree_of_phiCond_of_injective_chars
-- name    : UpperTheory.V.CA.exists_multFree_of_phiCond_of_injective_chars
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:28.816294+00:00
-- url     : https://prove2.me/theorems/2ea8e2a1-3fce-5b4d-a3c7-778340e6f007
-- title:
--   CA: exists mult Free of phi Cond of injective chars
-- statement:
--   The CA construction uses the exists mult Free of phi Cond of injective chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/GammaOneGammaZeroHomogeneousCocyclesFinite.lean#L61-L72

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_aa.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GammaOneGammaZeroHomogeneousCocyclesFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.exists_multFree_of_phiCond_of_injective_chars :
    ∀ (l : ℕ) [Fact l.Prime] {n : ℕ} {k G : Type} [Field k] [Finite k] [CharP k l] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (χ : Fin n → G →* kˣ), PhiCond G l → (∀ i, IsOpen ((χ i).ker : Set G)) → Function.Injective χ → ∃ h, MultFree χ h := by sorry
