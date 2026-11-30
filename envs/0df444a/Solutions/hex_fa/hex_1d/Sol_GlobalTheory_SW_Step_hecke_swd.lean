-- Prove2me | solution 1 for GlobalTheory.SW.Step.hecke_swd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:34.173607+00:00
-- url     : https://prove2.me/submissions/2f2dedb9-28dd-429e-9341-e22ff5a6a829

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_b4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicit
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionCommPositiveUnitaryGroupStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_e7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmFieldStatement
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumNbStatement
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistedSiegelWeilDifferenceBoundedStatement
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeckeRelationAdmissibleFamilyPointwiseStatement
import Definitions.hex_e5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilFormulaDegreeSucc
import Theorems.hex_8c.hex_99.Thm_GlobalTheory_SW_Step_isSB_of_adm
import Theorems.hex_b0.hex_24.Thm_GlobalTheory_SW_Step_swd_sum
import Theorems.hex_4c.hex_a7.Thm_GlobalTheory_SW_Step_swd_nb
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_SW_Cusp_isSB_of_adm
import Theorems.hex_7c.hex_58.Thm_GlobalTheory_SW_Parab_isSB_chiH
import Theorems.hex_57.hex_e6.Thm_GlobalTheory_SW_TwistBound_isSB_of_adm
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SW_twist_admissible
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_T_hecke_relation_admissibleFamily_pointwise
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_rationalSchwartzBruhat_algebra_integral_linear
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_T_siegelWeilDifference_automorphy_linearity
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Step
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.Step
theorem _root_.solution (hΨ : IsType Ψ) (hn : Even n) (hN : 4 * N < n) {M R q : ℕ} {P : Ideal (𝓞 E)}
    {φ : Fam E n N} (h : admitted M R φ) (hP : GoodPrime (R * M) q P) {𝔛 : Lt E N} (h1 : 𝔛.FG)
    (h2 : Agree (R * M) 𝔛 (stdL E N)) :
    ∃ (A : ℕ) (XA XB : Fin A → Lt E N) (β : Fin A → Fin (q ^ N) → Matrix (Fin N) (Fin N) E),
      A * (q - 1) = q ^ N - 1 ∧
      (∀ i, (XA i).FG ∧ Agree (R * M) (XA i) (stdL E N) ∧ gidx (XA i) = q * gidx 𝔛 ∧
        (XB i).FG ∧ Agree (R * M) (XB i) (stdL E N) ∧ q * gidx (XB i) = gidx 𝔛 ∧
        ∀ j, ccT (β i j) = β i j) ∧
      ∀ Z ∈ Hn Ψ N, ((q : ℂ) ^ N - 1) * ((q : ℂ) ^ n + (q : ℂ) ^ N) *
          swd Ψ M (twist R 𝔛 φ) Z 0 0 =
        ((q : ℂ) - 1) * ((q : ℂ) ^ n * ∑ i, swd Ψ M (twist R (XA i) φ) Z 0 0 +
          ∑ i, ∑ j, swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0) := by
  obtain ⟨A, XA, XB, β, hA, hX, hid⟩ := GlobalTheory.T.hecke_relation_admissibleFamily_pointwise E Ψ hΨ n N M R q P φ 𝔛 h h1 h2 hP
  refine ⟨A, XA, XB, β, hA, hX, fun Z hZ => ?_⟩
  have hM := h.pos.1
  have hP' : GoodPrime M q P := ⟨hP.1, Nat.Coprime.coprime_mul_left_right hP.2.1, hP.2.2⟩
  have adm : ∀ Y : Lt E N, Y.FG → Agree (R * M) Y (stdL E N) → ∃ R', admitted M R' (twist R Y φ) :=
    fun Y a b => (twist_admissible E n N M R φ Y h a b).2.2.2.2.1
  have sb : ∀ Y : Lt E N, Y.FG → Agree (R * M) Y (stdL E N) → ∀ Λ ∈ Vset E n M,
      IsSB (twist R Y φ Λ) := fun Y a b Λ hΛ => isSB_of_adm hΨ hn (adm Y a b).choose_spec hΛ
  have aut := fun (ψ : Fam E n N) hψ => GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M ψ hM hψ Z hZ
  have sbs : ∀ (c : ℂ) (ψ : Fam E n N), (∀ Λ ∈ Vset E n M, IsSB (ψ Λ)) →
      ∀ Λ ∈ Vset E n M, IsSB ((c • ψ) Λ) := fun c ψ hψ Λ hΛ =>
    (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear E _ _ _ _ (hψ Λ hΛ) (hψ Λ hΛ)).2.1 c
  have sba : ∀ (ψ ψ' : Fam E n N), (∀ Λ ∈ Vset E n M, IsSB (ψ Λ)) →
      (∀ Λ ∈ Vset E n M, IsSB (ψ' Λ)) → ∀ Λ ∈ Vset E n M, IsSB ((ψ + ψ') Λ) :=
    fun ψ ψ' hψ hψ' Λ hΛ => (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear E _ _ _ _ (hψ Λ hΛ) (hψ' Λ hΛ)).1
  obtain ⟨a1, a2⟩ := swd_sum hΨ hn hN hM hZ Finset.univ (fun i => twist R (XA i) φ)
    fun i => sb _ (hX i).1 (hX i).2.1
  have sbB : ∀ i, ∀ Λ ∈ Vset E n M, IsSB (twist R (XB i) φ Λ) :=
    fun i => sb _ (hX i).2.2.2.1 (hX i).2.2.2.2.1
  have b := fun i => swd_sum hΨ hn hN hM hZ Finset.univ
    (fun j Λ x => chiH Ψ (β i j) x * twist R (XB i) φ Λ x) fun j Λ hΛ => by
      simpa using Parab.isSB_chiH hΨ ((hX i).2.2.2.2.2.2 j) 1 (sbB i Λ hΛ)
  obtain ⟨b1, b2⟩ := swd_sum hΨ hn hN hM hZ Finset.univ _ fun i => (b i).1
  obtain ⟨R', hR'⟩ := adm 𝔛 h1 h2
  obtain ⟨c1, c2⟩ := swd_nb hΨ hn hN hR' hP' hZ
  have d1 := sb 𝔛 h1 h2
  have hL := sba _ _ (sbs ((q : ℂ) ^ n) _ a1) b1
  have e := (aut _ (sbs ((q : ℂ) - 1) _ hL)).2.2.2.2
    ((((q : ℂ) - 1) * (q : ℂ) ^ N) • (fun Λ x => ∑ᶠ Λ' ∈ Nb M P Λ, twist R 𝔛 φ Λ' x) +
      ((q : ℂ) ^ (2 * N) - (q : ℂ) ^ n) • twist R 𝔛 φ) (fun Λ hΛ => by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact (hid Λ hΛ x).symm)
  rw [(aut _ (sbs _ _ c1)).2.2.1 _ (sbs _ _ d1), (aut _ c1).2.2.2.1, (aut _ d1).2.2.2.1,
    (aut _ hL).2.2.2.1, (aut _ (sbs _ _ a1)).2.2.1 _ b1, (aut _ a1).2.2.2.1, a2, b2] at e
  have f : ∀ i, swd Ψ M (∑ j, fun Λ x => chiH Ψ (β i j) x * twist R (XB i) φ Λ x) Z 0 0 =
      ∑ j, swd Ψ M (twist R (XB i) φ) (fun τ => Z τ + (β i j).map τ.1) 0 0 := fun i => by
    rw [(b i).2]
    exact Finset.sum_congr rfl fun j _ => (aut _ (sbB i)).2.1 _ ((hX i).2.2.2.2.2.2 j)
  simp only [f] at e
  rw [← e]
  linear_combination (-(q : ℂ) ^ N) * c2
end GlobalTheory.SW.Step
