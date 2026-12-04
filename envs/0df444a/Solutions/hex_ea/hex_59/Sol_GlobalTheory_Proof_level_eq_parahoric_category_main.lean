-- Prove2me | solution 1 for GlobalTheory.Proof.level_eq_parahoric_category.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:11.301718+00:00
-- url     : https://prove2.me/submissions/574d473b-5259-4418-b56b-02a473abdaeb

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelEqParahoricCategory
import Theorems.hex_1c.hex_a1.Thm_GlobalTheory_Proof_level_eq_parahoric_category_cbe_mul
import Theorems.hex_7a.hex_15.Thm_GlobalTheory_Proof_level_eq_parahoric_category_conj_res
import Theorems.hex_53.hex_12.Thm_GlobalTheory_Proof_level_eq_parahoric_category_n1Arg_conj_eq
import Theorems.hex_60.hex_d7.Thm_GlobalTheory_QNormal_exists_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.level_eq_parahoric_category
namespace GlobalTheory.Proof.level_eq_parahoric_category
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (j : ℕ) (P : rowSG Pr sel mu) (h ρ : AutY X R j) (lev : LevI X.E X.K (R.N j) P.1), ρ ∈ Loc.R1 X.E (R.N j) (cOf R j) → prCat (Pr := Pr) cst.sharp j P.1 h ≤ GLint X.E (R.N j) P.1 → lev.H = (prCat (Pr := Pr) cst.sharp j P.1 h).subgroupOf (GLint X.E (R.N j) P.1) → (∀ (g : ↥lev.H) (r : AutY X R j), r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) h → (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g.1.1 x)) → ((lev.lam g : X.Kˣ) : X.K) = chiInv Ch sel mu cst j P h r) → ∃ lev' : LevI X.E X.K (R.N j) P.1, lev'.H = (prCat (Pr := Pr) cst.sharp j P.1 (ρ * h)).subgroupOf (GLint X.E (R.N j) P.1) ∧ (∀ (g : ↥lev'.H) (r : AutY X R j), r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) (ρ * h) → (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g.1.1 x)) → ((lev'.lam g : X.Kˣ) : X.K) = chiInv Ch sel mu cst j P (ρ * h) r) := by
  intro X Pr R Ch sel S mu cst j P h ρ lev hρ hle hH hlam
  obtain ⟨γ, hγ⟩ := exists_res hρ
  set H' := (prCat (Pr := Pr) cst.sharp j P.1 (ρ * h)).subgroupOf (GLint X.E (R.N j) P.1) with hH'
  have hmem : ∀ g : H', γ⁻¹ * g.1.1 * γ ∈ prCat (Pr := Pr) cst.sharp j P.1 h := by
    intro g
    obtain ⟨r, hr, hg⟩ := Subgroup.mem_subgroupOf.1 g.2
    exact ⟨_, cbe_mul _ hρ hr, conj_res hγ hg⟩
  have hmem2 : ∀ g : H', (⟨γ⁻¹ * g.1.1 * γ, hle (hmem g)⟩ : GLint X.E (R.N j) P.1) ∈ lev.H := by
    intro g
    rw [hH]
    exact Subgroup.mem_subgroupOf.2 (hmem g)
  let φ : H' →* lev.H := MonoidHom.mk' (fun g => ⟨⟨γ⁻¹ * g.1.1 * γ, hle (hmem g)⟩, hmem2 g⟩) (by
    intro a b
    refine Subtype.ext (Subtype.ext ?_)
    show γ⁻¹ * (a.1.1 * b.1.1) * γ = (γ⁻¹ * a.1.1 * γ) * (γ⁻¹ * b.1.1 * γ)
    group)
  refine ⟨⟨H', lev.lam.comp φ⟩, rfl, fun g r hr hg => ?_⟩
  have h1 := hlam (φ g) (ρ⁻¹ * r * ρ) (cbe_mul _ hρ hr) (conj_res hγ hg)
  refine h1.trans ?_
  have e : h⁻¹ * (ρ⁻¹ * r * ρ) * h = (ρ * h)⁻¹ * r * (ρ * h) := by group
  unfold chiInv
  rw [n1Arg_conj_eq hρ hr.1, e]
end GlobalTheory.Proof.level_eq_parahoric_category
