-- Prove2me | solution 2 for GlobalTheory.FlagAmple.BorelWeil.sum_smul_telescope
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:34:53.101233+00:00
-- url     : https://prove2.me/submissions/9546821b-bea0-4b28-8a21-d9dc30492574

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil
theorem _root_.solution {M : Type*} [AddCommGroup M] (f : ℕ → ℤ) (g : ℕ → M) (n : ℕ) :
    ∑ b ∈ Finset.range n, f b • g b =
      ∑ i ∈ Finset.Ico 1 n, (f i - f (i - 1)) • -(∑ a ∈ Finset.range i, g a) +
        f (n - 1) • ∑ a ∈ Finset.range n, g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
        Finset.sum_range_succ (fun a => g a) (n + 1)]
      simp only [Nat.add_sub_cancel, sub_smul, smul_neg, smul_add, neg_add, neg_neg]
      abel
