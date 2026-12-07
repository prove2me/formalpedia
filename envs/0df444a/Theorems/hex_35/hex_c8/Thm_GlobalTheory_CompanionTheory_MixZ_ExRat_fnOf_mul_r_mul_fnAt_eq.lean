-- Prove2me | Theorems.hex_35.hex_c8.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_fnOf_mul_r_mul_fnAt_eq
-- name    : GlobalTheory.CompanionTheory.MixZ.ExRat.fnOf_mul_r_mul_fnAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:53:42.807717+00:00
-- url     : https://prove2.me/theorems/35c83641-1781-5919-a2cd-859aea1a0a52
-- title:
--   Ex Rat: fn Of mul r mul fn At eq
-- statement:
--   The Ex Rat construction uses the fn Of mul r mul fn At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCycleRationalExists.lean#L236-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCycleRationalExists.lean#L236-L265

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_c0.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExists
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ExRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ MP ℤ m n)
variable {M : HermLB (mpStr ℤ m n)} {A : HermLine (Bk n)}
  {u : ∀ (b : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U b ⊓ mchart c)ˣ}

theorem GlobalTheory.CompanionTheory.MixZ.ExRat.fnOf_mul_r_mul_fnAt_eq (hu : RepBy M A u) {r : (M.restr i).B.ι → X.functionFieldˣ} (hr : IsRatSec (M.restr i).B r)
    {f g : Pol n} {α β : Fin (m + 1) → ℕ} (hf : IsMultiHomog f α) (hg : IsMultiHomog g β)
    (hd : ∀ k, (α k : ℤ) - β k = A.a k) (b : M.B.ι) (c : ∀ k, Bk n k)
    (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c) (hb : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b ⊓ mchart c))
    (e : fnI i _ hb (u b c).val * (r (fun _ => b) : X.functionField) * fnAt i c hc g = fnAt i c hc f)
    (b' : M.B.ι) (c' : ∀ k, Bk n k) (hc' : genericPoint X ∈ i ⁻¹ᵁ mchart c')
    (hb' : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b' ⊓ mchart c')) :
    fnOf _ hb' (i.app _ (u b' c').val) * (r (fun _ => b') : X.functionField) * fnAt i c' hc' g = fnAt i c' hc' f := by sorry
