-- Prove2me | solution 1 for GlobalTheory.T.alexanderWhitney_cup_leibniz_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:05.471541+00:00
-- url     : https://prove2.me/submissions/e2276016-ced5-4d9d-a3c7-e5d15ba07611

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupLeibnizEtale
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_81.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupLeibnizEtaleStatement
import Theorems.hex_6b.hex_cd.Thm_GlobalTheory_EtC_aw_leibniz_rule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m) (γ : Cochain ((chains R).obj E) K k) (γ₁ γ₂ : Cochain ((chains R).obj E) K (k + 1)), μ.IsAW hk α β γ → μ.IsAW (by omega) (δ n (n + 1) α) β γ₁ → μ.IsAW (by omega) α (δ m (m + 1) β) γ₂ → δ k (k + 1) γ = γ₁ + n.negOnePow • γ₂ := by
  first | exact @GlobalTheory.EtC.aw_leibniz_rule | exact GlobalTheory.EtC.aw_leibniz_rule | (intros; apply GlobalTheory.EtC.aw_leibniz_rule <;> assumption)
end _root_.GlobalTheory.T
