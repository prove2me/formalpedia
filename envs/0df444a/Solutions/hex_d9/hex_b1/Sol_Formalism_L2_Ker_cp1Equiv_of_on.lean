-- Prove2me | solution 1 for Formalism.L2.Ker.cp1Equiv_of_on
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:04:43.702686+00:00
-- url     : https://prove2.me/submissions/6e2d6960-faac-437f-85c4-96b8c3a00afe

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
theorem solution (h : Cp1EquivOn W Ch sel mu cst L T b hY) : Cp1Equiv W Ch sel mu cst L T b hY := by
  have h_cplEq1_of_on : {K : Type} → [Field K] → [NumberField K] → [StarRing K] → {S₀ S : GSD K} → (Y : Cpl S) → (k1 : S₀.D → S.D → Y.Yb → (S₀.V →ₗ[K] S.V)) → (h : CplEq1On Y k1) → (h0 : ∀ d₀ d y, y ∉ Y.ys d → k1 d₀ d y = 0) → CplEq1 Y k1 :=
    fun {K} [Field K] [NumberField K] [StarRing K] {S₀ S} Y k1 h h0 => by
      intro g₀ g d₀ d y
      by_cases hy : y ∈ Y.ys d
      · exact h g₀ g d₀ d y hy
      · rw [h0 d₀ d y hy, h0 _ _ _ (fun h' => hy ((Y.equiv g d y).1 h')), LinearMap.zero_comp, LinearMap.comp_zero]
  exact fun al =>
  h_cplEq1_of_on _ _ (h al) fun _ _ _ hy => if_neg hy
