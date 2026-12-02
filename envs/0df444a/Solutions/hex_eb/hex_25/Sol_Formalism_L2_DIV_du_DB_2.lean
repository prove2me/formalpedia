-- Prove2me | solution 2 for Formalism.L2.DIV.du_DB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:27.140739+00:00
-- url     : https://prove2.me/submissions/b825e113-a988-468d-8e21-0e8ccf07ac17

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_39.hex_80.Thm_Formalism_L2_DIV_du_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hBA : BasisAtEx) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    ∃ (m : ℕ) (x φ : Fin m → Fin n → K), (∀ i, x i ∈ M) ∧ (∀ i, φ i ∈ dualFr M) ∧
      ∀ a b, ∑ i, x i a * φ i b = if a = b then 1 else 0 := by
  obtain ⟨m, f, g, hfg⟩ := (Submodule.mem_span_set').1 (du_one_mem hBA M hM)
  have hg : ∀ i, ∃ x ∈ M, ∃ φ ∈ dualFr M, (g i : Matrix (Fin n) (Fin n) K) = Matrix.vecMulVec x φ := fun i => (g i).2
  choose x hx φ hφ hxφ using hg
  refine ⟨m, fun i => f i • x i, φ, fun i => Submodule.smul_mem _ _ (hx i), hφ, fun a b => ?_⟩
  have := congrFun (congrFun hfg a) b
  rw [Matrix.sum_apply, Matrix.one_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, hxφ, Matrix.vecMulVec_apply]
  show (f i • x i) a * φ i b = _
  rw [Pi.smul_apply, smul_mul_assoc]
end Formalism.L2.DIV
