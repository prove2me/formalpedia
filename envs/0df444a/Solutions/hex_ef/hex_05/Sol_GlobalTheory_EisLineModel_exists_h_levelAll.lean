-- Prove2me | solution 1 for GlobalTheory.EisLineModel.exists_h_levelAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:02:07.21012+00:00
-- url     : https://prove2.me/submissions/8605a07f-076d-4458-a52a-2620ccc59e3e

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_Doubling_isCompact_levelAll
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_Doubling_iwAbs_mul_of_triv
import Theorems.hex_49.hex_0a.Thm_GlobalTheory_Doubling_t2Space_tensorProduct_finiteExtension
import Theorems.hex_53.hex_35.Thm_GlobalTheory_Doubling_triv_of_isCompact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
namespace GlobalTheory.EisLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem exists_h {x y : Matrix (Fin n) (Fin 1) E} (hxy : cT (σ : E →+* E) y * J * x = 1) {K : Subgroup (GAd σ J)}
    (hK : IsCompact (K : Set (GAd σ J))) : ∃ h : GAd σ J → ℝ, ∀ p, ∀ l : (AF F ⊗[F] E)ˣ,
      (matHom _ σ J p).1 * adMat F x = l.1 • adMat F x → ∀ k ∈ K, h (p * k) = absE F E l := by
  haveI := GlobalTheory.Doubling.isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  haveI : T2Space (AF F) := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  haveI := GlobalTheory.Doubling.t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := AF F)
  let φ : GAd σ J → AF F ⊗[F] E := fun p => (adMat F (cT (σ : E →+* E) y * J) * ((matHom _ σ J p).1 * adMat F x)) 0 0
  have hφ : ∀ p (l : AF F ⊗[F] E), (matHom _ σ J p).1 * adMat F x = l • adMat F x → φ p = l := fun p l e => by
    simp only [φ, e, Matrix.mul_smul, adMat, ← Matrix.map_mul, hxy]
    simp
  have hm : Continuous fun p : GAd σ J => (matHom _ σ J p).1 := Units.continuous_val.comp continuous_subtype_val
  have cφ : Continuous φ := (continuous_const.matrix_mul (hm.matrix_mul continuous_const)).matrix_elem 0 0
  let Q : GAd σ J → Prop := fun p => (matHom _ σ J p).1 * adMat F x = φ p • adMat F x
  have hmul : ∀ p q, Q p → Q q → (matHom _ σ J (p * q)).1 * adMat F x = (φ p * φ q) • adMat F x := fun p q hp hq => by
    rw [map_mul, Units.val_mul, Matrix.mul_assoc, hq, Matrix.mul_smul, hp, smul_smul, mul_comm]
  have hQ : ∀ p q, Q p → Q q → Q (p * q) := fun p q hp hq => by
    have := hmul p q hp hq
    rw [← hφ _ _ this] at this; exact this
  have h1 : φ 1 = 1 := hφ 1 1 (by simp)
  let P : Subgroup (GAd σ J) :=
    { carrier := {p | Q p ∧ Q p⁻¹}
      one_mem' := by simp [Q, h1]
      mul_mem' := fun {p q} hp hq => ⟨hQ _ _ hp.1 hq.1, by rw [_root_.mul_inv_rev]; exact hQ _ _ hq.2 hp.2⟩
      inv_mem' := fun {p} hp => ⟨hp.2, by rw [inv_inv]; exact hp.1⟩ }
  have hi : ∀ p : P, φ p * φ (p : GAd σ J)⁻¹ = 1 := fun p => by
    rw [← hφ _ _ (hmul _ _ p.2.1 p.2.2), mul_inv_cancel, h1]
  let u : P →* (AF F ⊗[F] E)ˣ :=
    { toFun := fun p => ⟨φ p, φ (p : GAd σ J)⁻¹, hi p, by rw [mul_comm]; exact hi p⟩
      map_one' := Units.ext h1
      map_mul' := fun p q => Units.ext (hφ _ _ (hmul _ _ p.2.1 q.2.1)) }
  have cu : Continuous u := Units.continuous_iff.2
    ⟨cφ.comp continuous_subtype_val, cφ.comp continuous_subtype_val.inv⟩
  have cQ : IsClosed {p | Q p} := isClosed_eq (hm.matrix_mul continuous_const) (cφ.smul continuous_const)
  have cP : IsClosed (P : Set (GAd σ J)) := cQ.inter (cQ.preimage continuous_inv)
  have ht := GlobalTheory.Doubling.triv_of_isCompact (δ := (absE F E).comp u) cP (GlobalTheory.Doubling.continuous_absE.comp cu) hK
  refine ⟨fun g => GlobalTheory.Doubling.iwAbs ((absE F E).comp u) K g, fun p l hp k hk => ?_⟩
  have hp' : (matHom _ σ J p⁻¹).1 * adMat F x = l⁻¹.1 • adMat F x := by
    have := congrArg (fun z => l⁻¹.1 • ((matHom _ σ J p⁻¹).1 * z)) hp
    simp only [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mul,
      Matrix.mul_smul, smul_smul] at this
    simpa using this.symm
  have hP : p ∈ P := ⟨by have := hp; rw [← hφ _ _ hp] at this; exact this, by have := hp'; rw [← hφ _ _ hp'] at this; exact this⟩
  have := GlobalTheory.Doubling.iwAbs_mul_of_triv ht ⟨p, hP⟩ hk
  have e : u ⟨p, hP⟩ = l := Units.ext (hφ _ _ hp)
  simp only [MonoidHom.comp_apply, e] at this
  exact congrArg NNReal.toReal this
end GlobalTheory.EisLineModel
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (hc : IsCMExt F E σ) {x y : Matrix (Fin n) (Fin 1) E} (hxy : cT (σ : E →+* E) y * J * x = 1)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (a : GL (Fin n) (AF F ⊗[F] E)) :
    ∃ h : GAd σ J → ℝ, ∀ p, ∀ l : (AF F ⊗[F] E)ˣ,
      (matHom _ σ J p).1 * adMat F x = l.1 • adMat F x → ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E l := by
  exact exists_h hxy (GlobalTheory.Doubling.isCompact_levelAll hc _ _ _)
