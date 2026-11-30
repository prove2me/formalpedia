-- Prove2me | solution 1 for GlobalTheory.KeyConst.value_spAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:47:24.916624+00:00
-- url     : https://prove2.me/submissions/02df2170-e362-46ed-8f90-c3c2885bd36a

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ProdCompEqOfFiniteFamily
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Theorems.hex_be.hex_16.Thm_GlobalTheory_KeyConst_value_eq
import Theorems.hex_34.hex_00.Thm_GlobalTheory_SpMove_normalAt_spAct
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyConst
namespace GlobalTheory.KeyConst
theorem _root_.solution {g c N : ℕ} {ka : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ} (hk : KaRuleK g c N ka)
    (n n' k k' : Fin g → ℤ) (U V : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (hU : ∀ (x : KeyIn ℂ) (h : x.P.g = g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ),
        NormalAt x τ 1 (fun i => (n (i.cast h) : ℂ) / 2) (fun i => (n' (i.cast h) : ℂ) / 2) 1 →
        (ka ℂ x : ℂ) = U (τ.submatrix (Fin.cast h.symm) (Fin.cast h.symm)))
    (hV : ∀ (x : KeyIn ℂ) (h : x.P.g = g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ),
        NormalAt x τ 1 (fun i => (k (i.cast h) : ℂ) / 2) (fun i => (k' (i.cast h) : ℂ) / 2) 1 →
        (ka ℂ x : ℂ) = V (τ.submatrix (Fin.cast h.symm) (Fin.cast h.symm)))
    (sp : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hsp : sp ∈ Matrix.symplecticGroup (Fin g) ℤ)
    (hL : ThetaLaw g sp n n' k k') (τ : Matrix (Fin g) (Fin g) ℂ) (x : KeyIn ℂ) (h : x.P.g = g)
    (hx : NormalAt x (τ.submatrix (Fin.cast h) (Fin.cast h)) 1 (fun i => (n (i.cast h) : ℂ) / 2)
      (fun i => (n' (i.cast h) : ℂ) / 2) 1) :
    U τ = V (Key.Chi.spAct sp τ) := by
  subst h
  have hx' : NormalAt x τ 1 (fun i => (n i : ℂ) / 2) (fun i => (n' i : ℂ) / 2) 1 := hx
  obtain ⟨M', c', hc', e, hN⟩ := GlobalTheory.SpMove.normalAt_spAct x τ 1 1 sp n n' k k' hsp hL one_ne_zero hx'
  have e' : M'.det ^ 4 / c' ^ 8 = 1 := by rw [e]; simp
  have hM' : M'.det ≠ 0 := fun h0 => by rw [h0] at e'; simp at e'
  have h1 : (ka ℂ x : ℂ) = U τ := hU x rfl τ hx'
  have h2 : (ka ℂ x : ℂ) = V (Key.Chi.spAct sp τ) * (M'.det ^ 4 / c' ^ 8) ^ c :=
    value_eq hk (fun i => (k i : ℂ) / 2) (fun i => (k' i : ℂ) / 2) V hV x rfl _ M' c' hc' hM' hN
  rw [e', _root_.one_pow, _root_.mul_one] at h2
  rw [← h1, h2]
end GlobalTheory.KeyConst
