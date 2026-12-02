-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FlagClose.prod_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:31:39.949164+00:00
-- url     : https://prove2.me/submissions/e4377d9d-3b35-4f77-9156-ff466eb132f8

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_45.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupGenerationStatement
import Definitions.hex_77.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalLengthsStatement
import Definitions.hex_84.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisIdealsStatement
import Definitions.hex_91.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisLengthsStatement
import Definitions.hex_be.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGeneratesStatement
import Definitions.hex_53.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisColengthStatement
import Definitions.hex_18.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEqualityStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_28.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusValuationStatement
import Definitions.hex_a2.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NonFundamentalEigenLeSquareAugmentationStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_52.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagComparisonTheorem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FlagClose
variable {R : Type} [CommRing R] {F : Type} [Field F] [Fintype F]
namespace GlobalTheory.CompanionTheory.Ar.GR.FlagClose
theorem _root_.solution {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (σ : MulChar F R)
    (ho : orderOf σ = p ^ f - 1)
    (hfund : ∀ m, IsFund p (σ ^ m) → ∃ n < f, σ ^ m = σ ^ p ^ n)
    (L : MulChar F R → NNReal) (h1 : ∀ χ, ¬ IsFund p χ → L χ = 1) :
    ∏ m ∈ Finset.Icc 1 (p ^ f - 1), L (σ ^ m) = ∏ s : Fin f, L (σ ^ p ^ (s : ℕ)) := by
  have hp2 := hp.two_le
  have hle : ∀ n < f, 1 ≤ p ^ n ∧ p ^ n ≤ p ^ f - 1 := by
    intro n hn
    refine ⟨Nat.one_le_pow _ _ hp.pos, ?_⟩
    have h2 : p ^ (n + 1) ≤ p ^ f := Nat.pow_le_pow_right hp.pos hn
    have h3 : p ^ (n + 1) = p ^ n * p := pow_succ p n
    have h4 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
    have h5 : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left _ hp2
    omega
  have hinj : Function.Injective (fun s : Fin f => p ^ (s : ℕ)) := fun a b e =>
    Fin.ext (Nat.pow_right_injective hp2 e)
  have himg : ∏ s : Fin f, L (σ ^ p ^ (s : ℕ)) =
      ∏ m ∈ (Finset.univ : Finset (Fin f)).image (fun s : Fin f => p ^ (s : ℕ)), L (σ ^ m) := by
    rw [Finset.prod_image (fun a _ b _ e => hinj e)]
  rw [himg]
  symm
  apply Finset.prod_subset
  · intro m hm
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.mem_Icc.2 (hle s s.2)
  · intro m hm hnot
    apply h1
    intro hfm
    obtain ⟨n, hn, e⟩ := hfund m hfm
    apply hnot
    refine Finset.mem_image.2 ⟨⟨n, hn⟩, Finset.mem_univ _, ?_⟩
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    obtain ⟨hn1, hn2⟩ := hle n hn
    have hmod : m ≡ p ^ n [MOD orderOf σ] := pow_eq_pow_iff_modEq.1 e
    rw [ho] at hmod
    refine (Nat.ModEq.eq_of_abs_lt hmod ?_).symm
    rw [abs_lt]
    omega
end GlobalTheory.CompanionTheory.Ar.GR.FlagClose
