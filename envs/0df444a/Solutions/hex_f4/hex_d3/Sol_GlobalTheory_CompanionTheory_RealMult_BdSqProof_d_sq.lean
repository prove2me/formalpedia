-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.BdSqProof.d_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:22:24.696255+00:00
-- url     : https://prove2.me/submissions/7c462961-ea71-4f49-92fa-7aae861f105b

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_31.hex_83.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_a_sq
import Theorems.hex_38.hex_c7.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cross
import Theorems.hex_b0.hex_10.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_b_sq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
  (c : ι → ι → ι → ℂ) (L an cr : ι → R)
namespace GlobalTheory.CompanionTheory.RealMult.BdSqProof
theorem _root_.solution (hL : ∀ i j, L i * L j - L j * L i = ∑ k, c i j k • L k) (h1 : ∀ i j, Commute (L i) (an j))
    (h2 : ∀ i j, Commute (L i) (cr j)) (hanti : ∀ i j k, c i j k = -c j i k)
    (hJ : ∀ p q r k, ∑ i, c p q i * c i r k + ∑ i, c q r i * c i p k + ∑ i, c r p i * c i q k = 0)
    (haa : ∀ i j, an i * an j + an j * an i = 0) (hcc : ∀ i j, cr i * cr j + cr j * cr i = 0)
    (hac : ∀ i j, an i * cr j + cr j * an i = if i = j then 1 else 0) :
    ((∑ i, L i * an i) + (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • (cr k * an j * an i)) *
      ((∑ i, L i * an i) + (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • (cr k * an j * an i)) = 0 := by
  have hA := a_sq c L an hL h1 haa
  have hC := cross c L an cr h1 h2 haa hac
  have hB := b_sq c an cr hanti hJ haa hcc hac
  generalize (∑ i, L i * an i) = A at *
  generalize (∑ i, ∑ j, ∑ k, c i j k • (cr k * an j * an i)) = B at *
  generalize (∑ i, ∑ j, ∑ k, c i j k • (L k * (an i * an j))) = T at *
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hB, smul_zero, smul_zero,
    add_zero, add_assoc, ← smul_add, hC, hA, smul_neg, add_neg_cancel]
end GlobalTheory.CompanionTheory.RealMult.BdSqProof
