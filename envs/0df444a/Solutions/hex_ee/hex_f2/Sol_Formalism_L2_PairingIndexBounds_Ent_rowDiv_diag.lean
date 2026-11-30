-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.rowDiv_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:44.382138+00:00
-- url     : https://prove2.me/submissions/e5966f39-feb3-42c6-8015-12480ba78387

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_20.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Ent_rowGen_diag_monomial
import Theorems.hex_3f.hex_1f.Thm_Formalism_L2_PairingIndexBounds_Ent_weight_rowInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {n : ℕ} (a : Fin n) (k : ℕ) (f : MvPolynomial (Fin n × Fin n) R) (z : ℤ)
    (hf : IsWeightedHomogeneous (rowInd a) f z) : rowDiv R a a k f = (z.toNat.choose k) • f := by
  classical
  have e : ∀ d ∈ f.support, rowDiv R a a k (monomial d (coeff d f)) = (z.toNat.choose k) • monomial d (coeff d f) := by
    intro d hd
    have hw := hf (mem_support_iff.mp hd)
    rw [weight_rowInd] at hw
    rw [rowDiv, rowGen_diag_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow, ← hw, Int.toNat_natCast,
      mul_comm, ← nsmul_eq_mul]
  conv_lhs => rw [f.as_sum]
  rw [show rowDiv R a a k (∑ d ∈ f.support, monomial d (coeff d f)) = rowDivL a a k (∑ d ∈ f.support, monomial d (coeff d f))
    from rfl, map_sum]
  conv_rhs => rw [f.as_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl e
end Formalism.L2.PairingIndexBounds.Ent
