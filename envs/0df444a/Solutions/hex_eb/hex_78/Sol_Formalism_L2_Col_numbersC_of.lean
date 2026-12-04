-- Prove2me | solution 1 for Formalism.L2.Col.numbersC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:28.95323+00:00
-- url     : https://prove2.me/submissions/8ebabbb6-f72a-4b60-8c8f-3781d3917407

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable (Pr R)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) {C₀ a b' L eta S : ℝ} (hL : 1 ≤ L) (hv : 1 ≤ vC X) (hav : Real.log (a * vC X) ≤ L)
    (hb : 1 ≤ b') (hba : b' ≤ a) (hT : logTC Pr u ≤ C₀ * R.m * L) (hg : loggC Pr ≤ C₀ * L) (he : 0 ≤ eta) (hS : 0 ≤ S)
    (hsm : S + eta + (R.m : ℝ) * R.t ≤ b') (hsq : (R.N R.m : ℝ) ^ 2 * (L + logTC Pr u) ≤ R.N R.m * b')
    (hlin : (R.N R.m : ℝ) * L + logTC Pr u ≤ b') (hpow : (1 + 2 * C₀) * (R.m : ℝ) ^ 3 * R.N R.m ≤ b') :
    NumbersC Pr R u C₀ a b' L eta S where
  one_le_L := hL
  one_le_v := hv
  log_av := hav
  one_le_b' := hb
  b'_le_a := hba
  logT_nonneg := Real.log_natCast_nonneg _
  logT_le := hT
  logg_nonneg := by
    unfold loggC
    rw [← Nat.cast_mul]
    exact Real.log_natCast_nonneg _
  logg_le := hg
  one_le_k := by have := R.m_add_three_le_k; omega
  one_le_m := by have := R.two_le_m; omega
  N_eq := rfl
  eta_nonneg := he
  S_nonneg := hS
  small := hsm
  sq := hsq
  lin := hlin
  pow := hpow
end Formalism.L2.Col
