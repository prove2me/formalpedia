-- Prove2me | solution 1 for GlobalTheory.T.normalizedThetaVector_isometry_isTheta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:27:27.241963+00:00
-- url     : https://prove2.me/submissions/07ff783c-5623-4c9c-bc21-077152b4e1bc

import Mathlib
import Definitions.hex_42.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedThetaVectorIsometryIsTheta
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_7c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedThetaVectorIsometryIsThetaStatement
import Theorems.hex_22.hex_dd.Thm_GlobalTheory_IsomTheta_isTheta_eNat_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → δ ≠ 0 → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → ∀ (g : ℕ) (S : JMB.Setup g) (e : VC D N N' ≃L[ℂ] (Fin g → ℂ)), S.d = D.host.d → (∀ x, e x ∈ S.La ↔ x ∈ La D B.tor L L') → (∀ x y, JMB.hf S.Hm (e x) (e y) = Hf D B.tor x y) → S.IsTheta (fun z => B.eNat χ N N' L L' (e.symm z)) := by
  first | exact @GlobalTheory.IsomTheta.isTheta_eNat_comp | exact GlobalTheory.IsomTheta.isTheta_eNat_comp | (intros; apply GlobalTheory.IsomTheta.isTheta_eNat_comp <;> assumption)
