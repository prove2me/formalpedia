-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS.sigma_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:52:54.218622+00:00
-- url     : https://prove2.me/submissions/03bd0226-16e1-496c-92e4-6f1a18b2354e

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
theorem _root_.solution {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}
    (hS : SetCS W d T₁ T₂ F b S η m) (i : ZMod n) :
    ⌈((1 : ℕ) + (b i + S + η : ℕ) : ℝ) / ((PD.p : ℝ) - 1) + 1⌉₊ ≤ 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ := by
  have hl11 : (11 : ℝ) ≤ (PD.p : ℝ) := by exact_mod_cast hS.2.1
  have hl1 : (0 : ℝ) < (PD.p : ℝ) - 1 := by linarith
  have hbi : b i ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ i)
  have hX : ((1 : ℕ) + (b i + S + η : ℕ) : ℝ) ≤ ((hpar n b S + η : ℕ) : ℝ) + 1 := by
    unfold hpar; push_cast
    have : (b i : ℝ) ≤ (Finset.univ.sup b : ℕ) := by exact_mod_cast hbi
    linarith
  have hcD1 : (1 : ℝ) ≤ cD PD.p (hpar n b S + η) := by
    unfold cD
    have : 0 ≤ (((hpar n b S + η : ℕ) : ℝ) + 1) / ((PD.p : ℝ) - 1) := by positivity
    linarith
  have hx : ((1 : ℕ) + (b i + S + η : ℕ) : ℝ) / ((PD.p : ℝ) - 1) + 1 ≤ cD PD.p (hpar n b S + η) := by
    unfold cD
    have := div_le_div_of_nonneg_right hX hl1.le
    linarith
  have hfl1 : 1 ≤ ⌊cD PD.p (hpar n b S + η)⌋₊ := Nat.le_floor (by exact_mod_cast hcD1)
  have hlt : cD PD.p (hpar n b S + η) < (⌊cD PD.p (hpar n b S + η)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Nat.ceil_le]
  have : ((⌊cD PD.p (hpar n b S + η)⌋₊ : ℝ) + 1) ≤ ((2 * ⌊cD PD.p (hpar n b S + η)⌋₊ : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (⌊cD PD.p (hpar n b S + η)⌋₊ : ℝ) := by exact_mod_cast hfl1
    linarith
  linarith
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
