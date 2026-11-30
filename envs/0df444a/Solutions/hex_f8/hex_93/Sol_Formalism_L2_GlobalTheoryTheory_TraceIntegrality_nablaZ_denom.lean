-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nablaZ_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:02.924136+00:00
-- url     : https://prove2.me/submissions/cf125b54-d855-4333-805b-18803bd7ef7f

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Theorems.hex_c6.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weylQ_denom
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_36.hex_6f.Thm_Formalism_GradedWeylDivisibility_weylEqNablaQ
import Theorems.hex_cf.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_smul_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) (q : MvPolynomial (Fin r × Fin n) ℤ)
    (hq : q ∈ dualWeyl ℤ r n ν) : ∃ N : ℤ, N ≠ 0 ∧ N • q ∈ weyl ℤ r n hn ν := by
  have h1 : map (Int.castRingHom ℚ) q ∈ weyl ℚ r n hn ν := by
    rw [Formalism.GradedWeylDivisibility.weylEqNablaQ r n hn ν hν]
    exact Formalism.GradedWeylDivisibility.dualWeylMap ℤ ℚ _ r n ν q hq
  obtain ⟨N, hN, y, hy, e⟩ := weylQ_denom hn ν _ h1
  refine ⟨N, hN, ?_⟩
  have : N • q = y := by
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_smul_gen, eq_intCast, e]
  rw [this]
  exact hy
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
