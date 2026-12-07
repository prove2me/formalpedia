-- Prove2me | solution 1 for GlobalTheory.ConjLiftUnique.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:36.018213+00:00
-- url     : https://prove2.me/submissions/25ae2c59-75c7-4f32-a843-9b491658567f

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Definitions.hex_dc.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumUniqueAll
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_ed.hex_ec.Thm_GlobalTheory_ConjLiftUnique_exists_kop
import Theorems.hex_f5.hex_1d.Thm_GlobalTheory_ConjLiftUnique_exists_kset
import Theorems.hex_fa.hex_65.Thm_GlobalTheory_ConjLiftUnique_exists_unit_eigen
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_DefLift_FockAct_om_vac
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_FiniteFock_pureTensorO_smul
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_OrientedHeis_om_pureTensorO
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
open Matrix Formalism.MainNotions.S
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {S : D.what₂.Tau → SPar} {M : DSModel W S}
theorem solution (hω : IsWeilDatumO ψ V W χV χW ω) (hθ : IsInfFam θ) (kV : V.SigOK) (kW : W.SigOK)
    (hV : ∀ τ, IsCartanInv (gramAt D V τ) 1) (h1 : LowSm M) (h2 : GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.LowIrr M) {c : CoefA V}
    {F : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] thetaSub ψ V W} (hF : Eqv θ ω F) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (hv : ∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO 1 (cart M τ)) f)
    {BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {B B' : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    {p : D.what₂.Tau → ℕ} (hB : ∀ τ, IsONBasis (gramAt D W τ) (cart M τ) (B τ) (p τ))
    (hB' : ∀ τ, IsONBasis (gramAt D W τ) (cart M τ) (B' τ) (p τ)) (Δ : PolF D W.rank V.rank) {v : ∀ ρ, lowT M ρ}
    (hn : ∀ ρ, ‖v ρ‖ = 1) {w : c.W}
    (he : (F (PiTensorProduct.tprod ℂ v) w).1 = pureTensorO ψ θ V W (fun _ => 1) (cart M) BV B f Δ) :
    ∃ (v' : ∀ ρ, lowT M ρ) (l : ℂ), (∀ ρ, ‖v' ρ‖ = 1) ∧ ‖l‖ = 1 ∧
      (F (PiTensorProduct.tprod ℂ v') w).1 = l • pureTensorO ψ θ V W (fun _ => 1) (cart M) BV B' f Δ := by
  classical
  have key : ∀ s : Finset D.what₂.Tau, ∃ (v' : ∀ ρ, lowT M ρ) (l : ℂ), (∀ ρ, ‖v' ρ‖ = 1) ∧ ‖l‖ = 1 ∧
      (F (PiTensorProduct.tprod ℂ v') w).1 =
        l • pureTensorO ψ θ V W (fun _ => 1) (cart M) BV (s.piecewise B' B) f Δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨v, 1, hn, norm_one, by rw [Finset.piecewise_empty, one_smul, he]⟩
    | insert τ s hτ ih =>
      obtain ⟨v', l, n1, n2, e⟩ := ih
      obtain ⟨-, g, g1, g2, -⟩ := exists_kop h1 h2 τ
      obtain ⟨k, hk, k1, k2, k3⟩ := exists_kset (M.fr_unit τ) (M.fr_gram τ) (hB τ) (hB' τ)
      have sp := GlobalTheory.PointAtPlaceHom.atTau_spec hθ W τ k1
      have e1 := hF.2 τ k hk v' (g ⟨k, hk⟩ (v' τ)) (g1 _ _) w
      generalize atTau θ W τ ((M.fr τ)⁻¹ * k * M.fr τ) = h at sp e1
      have s1 : compAt θ τ (Formalism.L2.Theta.mt W h) = (M.fr τ)⁻¹ * k * M.fr τ := sp.2.1
      have s2 : ∀ ρ, ρ ≠ τ → compAt θ ρ (Formalism.L2.Theta.mt W h) = 1 := sp.2.2
      have s0 : ∀ ρ, compAt θ ρ (Formalism.L2.Theta.mt V 1) = 1 := fun ρ => GlobalTheory.PointAtPlaceHom.infMat_one V (θ ρ)
      have cT : ∀ ρ, cart M ρ * compAt θ ρ (Formalism.L2.Theta.mt W h) = compAt θ ρ (Formalism.L2.Theta.mt W h) * cart M ρ :=
        fun ρ => by
          by_cases hρ : ρ = τ
          · subst hρ; rw [s1]; exact k3
          · rw [s2 ρ hρ, Matrix.one_mul, Matrix.mul_one]
      obtain ⟨a, a1, a2⟩ := exists_unit_eigen hω hf (GlobalTheory.DefLift.FockAct.om_vac hω hθ kV kW (sS := fun _ => 1) hV
        (GlobalTheory.Chain.VacVec.cart_isCartanInv M) hf hv (one_mem _) sp.1 (fun ρ => by rw [Matrix.one_mul, Matrix.mul_one]) cT)
      refine ⟨Function.update v' τ (g ⟨k, hk⟩ (v' τ)), l * a, fun ρ => ?_, by rw [norm_mul, n2, a1, one_mul], ?_⟩
      · by_cases hρ : ρ = τ
        · subst hρ; rw [Function.update_self, g2, n1]
        · rw [Function.update_of_ne hρ, n1]
      · rw [e1, e, map_smul, (GlobalTheory.OrientedHeis.om_pureTensorO D ψ θ V W χV χW ω hω hθ (fun _ => 1) (fun _ => 1) BV BV
          (cart M) (cart M) (s.piecewise B' B) ((insert τ s).piecewise B' B) 1 h
          (fun ρ => by rw [Matrix.one_mul, Matrix.mul_one]) cT (fun ρ => by rw [s0, Matrix.one_mul]) (fun ρ => ?_) f hf Δ).2,
          a2, GlobalTheory.FiniteFock.pureTensorO_smul, mul_smul]
        by_cases hρ : ρ = τ
        · subst hρ
          rw [s1, Finset.piecewise_insert_self, Finset.piecewise_eq_of_notMem _ _ _ hτ, k2]
        · rw [s2 ρ hρ, Matrix.one_mul, Finset.piecewise_insert_of_ne _ _ _ hρ]
  simpa only [Finset.piecewise_univ] using key Finset.univ
