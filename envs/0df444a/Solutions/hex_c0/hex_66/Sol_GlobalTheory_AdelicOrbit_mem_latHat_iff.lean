-- Prove2me | solution 1 for GlobalTheory.AdelicOrbit.mem_latHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:54.529133+00:00
-- url     : https://prove2.me/submissions/0af517bd-fa16-41e3-8ec2-19d0a949905d

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_9e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinPartInvSmulMemLatHatIffStabMulLevel
import Theorems.hex_19.hex_6e.Thm_GlobalTheory_AdelicOrbit_parts_inj
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_AdelicOrbit_exists_fin
import Theorems.hex_ce.hex_04.Thm_GlobalTheory_AdelicOrbit_exists_lift
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_AdelicOrbit_projFin_smul
import Theorems.hex_67.hex_a6.Thm_GlobalTheory_AdelicOrbit_projInf_smul
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeStabilizers_actV_eq
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.AdelicOrbit
namespace GlobalTheory.AdelicOrbit
theorem _root_.solution : StabTransitive → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → UnramifiedAtFinite F E → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ L : Submodule (𝓞 E) (Fin M → E), IsSelfDualLat σ J L → ∀ β : F, (β = 1 ∨ β = -1) → ∀ x : Fin 1 → Fin M → E, x 0 ∈ L → hE σ J (x 0) (x 0) = algebraMap F E β → ∀ h : HA (AF F) σ J, projFin (h⁻¹ • ratTup (F := F) (AF F) x) 0 ∈ latHat F E (L : Set (Fin M → E)) ↔ ∃ a ∈ Hstab (AF F) σ J x, a⁻¹ * h ∈ stab σ J (L : Set (Fin M → E)) := by
  intro hT F E _ _ _ _ _ σ hcm hur M J hJ L hL β hβ x hx hq h
  constructor
  · intro hm
    have hO := (hT F E σ hcm hur M J hJ L hL β hβ (x 0) hx hq).2.1
    obtain ⟨k', hk'⟩ := exists_fin σ J h⁻¹
    have h1 : k'⁻¹ ∈ {h : HA (Af F) σ J | actV (Af F) σ J h⁻¹ (fun i => inclR (F := F) (Af F) (x 0 i)) ∈
        latHat F E (L : Set (Fin M → E))} := by
      rw [Set.mem_setOf_eq, inv_inv, actV_eq, hk', ← projFin_smul]
      exact hm
    rw [hO] at h1
    obtain ⟨af, haf, kf, hkf, e⟩ := h1
    obtain ⟨a, ha1, ha2⟩ := exists_lift σ J af
    refine ⟨a, ?_, ?_⟩
    · change a • ratTup (F := F) (AF F) x = ratTup (F := F) (AF F) x
      funext c i
      obtain rfl : c = 0 := Subsingleton.elim _ _
      refine parts_inj _ _ ?_ ?_
      · rw [projInf_smul, ha2, Matrix.one_mulVec]
        rfl
      · have h2 := congrFun (projFin_smul σ J a x) i
        rw [ha1] at h2
        refine h2.trans ?_
        have h3 : af • ratTup (F := F) (Af F) (fun _ : Fin 1 => x 0) = ratTup (F := F) (Af F) (fun _ => x 0) := haf
        exact congrFun (congrFun h3 0) i
    · have e' : k' * af = kf⁻¹ := by
        have e2 : af * kf = k'⁻¹ := e
        rw [← inv_inv k', ← e2]
        group
      have h2 : h⁻¹ * a ∈ stab σ J (L : Set (Fin M → E)) := by
        intro y
        rw [Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.finMat_mul, ha1, ← hk', ← Matrix.mulVec_mulVec, ← actV_eq, ← actV_eq, ← actV_mul, e']
        exact (inv_mem hkf : kf⁻¹ ∈ stabLat (Af F) σ J (latHat F E (L : Set (Fin M → E)))) y
      have h3 := inv_mem h2
      rwa [_root_.mul_inv_rev, inv_inv] at h3
  · rintro ⟨a, ha, hk⟩
    have h1 : a⁻¹ • ratTup (F := F) (AF F) x = ratTup (F := F) (AF F) x := inv_mem ha
    have h2 : h⁻¹ • ratTup (F := F) (AF F) x = (a⁻¹ * h)⁻¹ • ratTup (F := F) (AF F) x := by
      conv_rhs => rw [← h1, ← mul_smul]
      congr 1
      group
    rw [h2, projFin_smul]
    exact ((inv_mem hk : (a⁻¹ * h)⁻¹ ∈ stab σ J (L : Set (Fin M → E))) _).1
      (AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, x 0, hx, rfl⟩)
end GlobalTheory.AdelicOrbit
