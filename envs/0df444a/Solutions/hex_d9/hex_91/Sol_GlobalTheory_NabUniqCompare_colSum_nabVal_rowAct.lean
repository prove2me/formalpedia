-- Prove2me | solution 1 for GlobalTheory.NabUniqCompare.colSum_nabVal_rowAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:51.271845+00:00
-- url     : https://prove2.me/submissions/dab6515c-9389-4aa7-90f6-4bee1874e011

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Theorems.hex_18.hex_93.Thm_GlobalTheory_FormalConnection_invariantDerivations_commute_formal_connection
import Theorems.hex_85.hex_fc.Thm_GlobalTheory_RowSpan_rowAct_X
import Theorems.hex_49.hex_c2.Thm_GlobalTheory_RowTriangular_dEnd_apply
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_RowTriangular_dEnd_comb
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_RowTriangular_dmon_eq
import Theorems.hex_3b.hex_ac.Thm_GlobalTheory_RowTriangular_dpoly_monomial
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_RowTriangular_prodForm_prod
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
open GlobalTheory.RowSpan GlobalTheory.RowTriangular ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped TensorProduct
namespace GlobalTheory.NabUniqCompare
theorem _root_.solution [StarRing (𝓞 E)] {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {d : ℕ}
    (B : Germ.FB S d (𝓞 E)) (hg : Germ.PS S 2 d) (k : ℕ) {n : ℕ} (f : Fin n → MvPowerSeries (Fin 1 × Fin d) S)
    (u u' : Lt1 Dw → Fin d → S) (g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) c.F)
    (hu : ∀ τ i e, u' ⟨τ, i⟩ e = ∑ j, algebraMap c.F S (g τ i j) * u ⟨τ, j⟩ e)
    (P : MvPolynomial (LtN Dw n) c.F) :
    colSum c (fun b α => B.nabVal S hg H.w0 k (f b) u' (MvPolynomial.monomial α 1)) P =
      colSum c (fun b α => B.nabVal S hg H.w0 k (f b) u (MvPolynomial.monomial α 1)) (rowAct g P) := by
  classical
  let Ψ : MvPolynomial (Lt1 Dw) S →ₐ[S] Module.End S (PS S 1 d) :=
    GlobalTheory.Wick.commEval S (fun ℓ => dEnd (B.FK S) (u ℓ)) fun i j => LinearMap.ext fun g => by
      simp only [Module.End.mul_apply, dEnd_apply]
      exact GlobalTheory.FormalConnection.invariantDerivations_commute_formal_connection S d (𝓞 E) S B _ _ g
  have hΨ : ∀ ℓ, Ψ (MvPolynomial.X ℓ) = dEnd (B.FK S) (u ℓ) := fun ℓ => GlobalTheory.Wick.commEval_X _ _ ℓ
  let s : Fin n → PS S 1 d := fun b => f b * FB.expS S ((k : S) • B.hL S hg H.w0)
  let lam : Fin n → MvPolynomial (Lt1 Dw) S →ₗ[S] S := fun b =>
    (MvPowerSeries.coeff 0) ∘ₗ (LinearMap.applyₗ (s b)) ∘ₗ Ψ.toLinearMap
  let T := ⨂[S] _ : Fin n, MvPolynomial (Lt1 Dw) S
  let sg : Fin n → (MvPolynomial (Lt1 Dw) S →ₐ[S] T) := fun b =>
    PiTensorProduct.singleAlgHom (R := S) (A := fun _ : Fin n => MvPolynomial (Lt1 Dw) S) b
  let φ : c.F →+* T := (algebraMap S T).comp (algebraMap c.F S)
  have key : ∀ (w : Lt1 Dw → Fin d → S) (x : Lt1 Dw → MvPolynomial (Lt1 Dw) S),
      (∀ ℓ, Ψ (x ℓ) = dEnd (B.FK S) (w ℓ)) → ∀ Q : MvPolynomial (LtN Dw n) c.F,
      colSum c (fun b α => B.nabVal S hg H.w0 k (f b) w (MvPolynomial.monomial α 1)) Q =
      prodForm lam (MvPolynomial.eval₂Hom φ (fun ℓ : LtN Dw n => sg ℓ.2.2 (x ⟨ℓ.1, ℓ.2.1⟩)) Q) := by
    intro w x hx Q
    rw [colSum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : ∏ ℓ : LtN Dw n, sg ℓ.2.2 (x ⟨ℓ.1, ℓ.2.1⟩) ^ m ℓ = ∏ b, sg b (∏ ℓ, x ℓ ^ colOf m b ℓ) := by
      simp only [map_prod, map_pow]
      rw [Finset.prod_comm]
      simp only [Fintype.prod_sigma, Fintype.prod_prod_type]
      rfl
    rw [e, RingHom.comp_apply, ← Algebra.smul_def (A := T), map_smul, prodForm_prod, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [FB.nabVal, dpoly_monomial, dmon_eq _ Ψ w x hx]
    rfl
  rw [key u MvPolynomial.X hΨ,
    key u' (fun ℓ => ∑ j, algebraMap c.F S (g ℓ.1 ℓ.2 j) • MvPolynomial.X ⟨ℓ.1, j⟩) (fun ℓ => by
      rw [dEnd_comb (B.FK S) (fun j => algebraMap c.F S (g ℓ.1 ℓ.2 j)) (fun j => u ⟨ℓ.1, j⟩) (u' ℓ) (hu ℓ.1 ℓ.2)]
      simp only [map_sum, map_smul, hΨ])]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C a => simp [rowAct]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ℓ hp =>
    rw [map_mul, map_mul, map_mul, hp, rowAct_X]
    congr 1
    simp only [MvPolynomial.eval₂Hom_X', map_sum, map_mul, MvPolynomial.eval₂Hom_C, map_smul]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def (A := T) _ _
end GlobalTheory.NabUniqCompare
