-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.lam_div_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:10.843757+00:00
-- url     : https://prove2.me/submissions/db290374-3d58-4974-84e3-e08876b2f34d

import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
import Theorems.hex_b9.hex_4d.Thm_Formalism_FourierDecayAlt_P_LagrangeExtraction_lagCo_ne_zero
import Theorems.hex_26.hex_94.Thm_Formalism_FourierDecayAlt_P_PBD_lagCo_ne_zero
import Theorems.hex_ae.hex_73.Thm_Formalism_FourierDecayAlt_P_SecondPolynomialClauses_lagCo_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {K d : ℕ} (grid : Fin K → Fin (d + 1) → ℝ) (hinj : ∀ b, Function.Injective (grid b))
    (n : Fin K → Fin (d + 1)) :
    0 < F7.thGrid grid n ∧
      |∏ b, F7.lagCo (grid b) (n b)| / F7.thGrid grid n = ∏ b, ∑ i, |F7.lagCo (grid b) i| := by
  have hs : ∀ b, 0 < ∑ i, |F7.lagCo (grid b) i| := fun b =>
    lt_of_lt_of_le (abs_pos.2 (PBD.lagCo_ne_zero _ (hinj b) (n b)))
      (Finset.single_le_sum (f := fun i => |F7.lagCo (grid b) i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _))
  have hl : ∀ b, 0 < |F7.lagCo (grid b) (n b)| := fun b => abs_pos.2 (PBD.lagCo_ne_zero _ (hinj b) (n b))
  have hth : 0 < F7.thGrid grid n := Finset.prod_pos fun b _ => div_pos (hl b) (hs b)
  refine ⟨hth, ?_⟩
  unfold F7.thGrid
  rw [Finset.abs_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  field_simp [(hl b).ne', (hs b).ne']
end Formalism.FourierDecayAlt.P.PBL
