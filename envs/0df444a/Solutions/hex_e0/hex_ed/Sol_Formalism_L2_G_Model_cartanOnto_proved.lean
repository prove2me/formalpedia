-- Prove2me | solution 1 for Formalism.L2.G.Model.cartanOnto_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:08:01.261411+00:00
-- url     : https://prove2.me/submissions/e796a201-8ced-4bc4-815a-67d913b76270

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_G_Model_rowAct_inv_right
import Theorems.hex_cb.hex_2e.Thm_Formalism_L2_G_Model_rowAct_inv_left
import Theorems.hex_38.hex_42.Thm_Formalism_L2_G_Model_dualWeyl_le_prod
import Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_56.hex_1e.Thm_Formalism_L2_G_Model_mul_mem_riemannRochSpace_add
import Theorems.hex_27.hex_0a.Thm_Formalism_L2_G_Model_toNat_add_last
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.flipOneThree.CartanOnto := by
  intro O Kf _ _ _ _ _ _ m lam mu Λ hΛ hl hm
  apply le_antisymm
  · obtain ⟨g, hg, rfl⟩ := hΛ
    have hinj : Function.Injective (algebraMap O Kf) := IsFractionRing.injective O Kf
    have hI := LatticeSystems.la_indep hinj
    have hlm : Antitone (lam + mu) := hl.add hm
    rw [LatticeSystems.H0_eq_twisted_nabla hI m lam hl g hg, LatticeSystems.H0_eq_twisted_nabla hI m mu hm g hg,
      LatticeSystems.H0_eq_twisted_nabla hI m (lam + mu) hlm g hg]
    set e : ℤ := lam (Fin.last m) with he
    set e' : ℤ := mu (Fin.last m) with he'
    let T : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O →ₗ[O] MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf :=
      ((LinearMap.lsmul Kf _ (g.det ^ (-(e + e')))).restrictScalars O) ∘ₗ
        ((rowAct Kf (n := m + 1) g⁻¹).toLinearMap.restrictScalars O) ∘ₗ
          (mapAlgHom (Algebra.ofId O Kf)).toLinearMap
    have hT : ∀ x, T x = g.det ^ (-(e + e')) • rowAct Kf g⁻¹ (map (algebraMap O Kf) x) := fun x => rfl
    intro X hX
    obtain ⟨X0, hX0, rfl⟩ := hX
    rw [toNat_add_last lam mu hl hm] at hX0
    obtain ⟨x, hx, hxe⟩ := hX0
    have hxe' : map (algebraMap O Kf) x = rowAct Kf g X0 := hxe
    have hXT : (LinearMap.restrictScalars O ((LinearMap.lsmul Kf (MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf))
        (g.det ^ (-(lam + mu) (Fin.last m))))) X0 = T x := by
      rw [hT, hxe', rowAct_inv_left Kf _ _ g hg]
      rfl
    rw [hXT]
    have hx2 := dualWeyl_le_prod O (m + 1) (m + 1) _ _ (toNat_antitone lam hl) (toNat_antitone mu hm) hx
    have key : ProdSpan O (m + 1) (m + 1) (fun t => (lam t - lam (Fin.last m)).toNat)
        (fun t => (mu t - mu (Fin.last m)).toNat) ≤
        (Submodule.span O {X | ∃ F ∈ nablaLTw O Kf m lam g, ∃ G ∈ nablaLTw O Kf m mu g, X = F * G}).comap T := by
      unfold ProdSpan
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, f', hf', rfl⟩
      apply Submodule.subset_span
      refine ⟨g.det ^ (-e) • rowAct Kf g⁻¹ (map (algebraMap O Kf) f), ?_,
        g.det ^ (-e') • rowAct Kf g⁻¹ (map (algebraMap O Kf) f'), ?_, ?_⟩
      · exact ⟨rowAct Kf g⁻¹ (map (algebraMap O Kf) f), ⟨f, hf, (rowAct_inv_right Kf _ _ g hg _).symm⟩, rfl⟩
      · exact ⟨rowAct Kf g⁻¹ (map (algebraMap O Kf) f'), ⟨f', hf', (rowAct_inv_right Kf _ _ g hg _).symm⟩, rfl⟩
      · rw [hT, map_mul, map_mul, smul_mul_smul_comm, neg_add, zpow_add₀ hg.ne_zero]
    exact key hx2
  · rw [Submodule.span_le]
    rintro _ ⟨F, hF, G, hG, rfl⟩
    exact mul_mem_riemannRochSpace_add O Kf m lam mu hl hm Λ hF hG
end Formalism.L2.G.Model
