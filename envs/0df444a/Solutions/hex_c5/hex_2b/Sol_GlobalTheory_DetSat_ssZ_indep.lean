-- Prove2me | solution 1 for GlobalTheory.DetSat.ssZ_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:34:33.467884+00:00
-- url     : https://prove2.me/submissions/953ae652-5522-4326-887f-7ebd12608bc1

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
import Theorems.hex_70.hex_f4.Thm_Formalism_GradedWeylDivisibility_column_lex_bideterminant
import Theorems.hex_af.hex_77.Thm_Formalism_GradedWeylDivisibility_ldbasis_linearIndependent
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DetSat
namespace GlobalTheory.DetSat
theorem _root_.solution (k : Type) [Field k] (n : ℕ) (ν : Fin n → ℕ) :
    LinearIndependent k (fun m => map (Int.castRingHom k) (ssZ n ν m)) := by
  have h : ∀ m, (Formalism.GradedWeylDivisibility.colLex n n).degree (map (Int.castRingHom k) (ssZ n ν m)) = m.1 ∧
      (Formalism.GradedWeylDivisibility.colLex n n).leadingCoeff (map (Int.castRingHom k) (ssZ n ν m)) = 1 := fun m => by
    obtain ⟨hd, -, N, sz, hsz, I, -, hI, hb⟩ := (Formalism.GradedWeylDivisibility.sSBasis ℤ n n ν).choose_spec.2 m
    have hb' : ssZ n ν m = Formalism.GradedWeylDivisibility.bideterminant ℤ sz hsz I := hb
    have hd' : (Formalism.GradedWeylDivisibility.colLex n n).degree (ssZ n ν m) = m.1 := hd
    rw [hb', (Formalism.GradedWeylDivisibility.column_lex_bideterminant ℤ n n N sz hsz I hI).1] at hd'
    rw [hb', Formalism.GradedWeylDivisibility.ldlat_map_bidet, ← hd']
    exact Formalism.GradedWeylDivisibility.column_lex_bideterminant k n n N sz hsz I hI
  refine Formalism.GradedWeylDivisibility.ldbasis_linearIndependent (Formalism.GradedWeylDivisibility.colLex n n) _ (fun m m' e => ?_) fun m => (h m).2
  exact Subtype.ext ((h m).1.symm.trans (e.trans (h m').1))
end GlobalTheory.DetSat
