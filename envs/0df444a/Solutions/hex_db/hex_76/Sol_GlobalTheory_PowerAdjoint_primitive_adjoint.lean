-- Prove2me | solution 1 for GlobalTheory.PowerAdjoint.primitive_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:30.722807+00:00
-- url     : https://prove2.me/submissions/e79c3e0c-a1e6-418b-9136-275b2d25b892

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegPreBundleMulLeft
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjoint
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_PowerAdjoint_form_left
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_PowerAdjoint_form_right
import Theorems.hex_b1.hex_af.Thm_GlobalTheory_PowerAdjoint_ofMul_comp_matrix
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PowerAdjoint
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.PowerAdjoint
theorem _root_.solution {P : LB (G2 B).left} (hP : P.IsLB) (hs : LBIso P (P.pull (lift (snd B B) (fst B B)).left))
    (hb : ∀ (T : Over S) (x x' y : T ⟶ B), ∃ t : LB.Gen (LB.LinComb P (K := Fin 3)
      ![(lift (x * x') y).left, (lift x y).left, (lift x' y).left] ![1, -1, -1]), t.IsGen)
    {Q : Over S} [GrpObj Q] [IsCommMonObj Q] {n : ℕ} (pr : Fin n → (Q ⟶ B)) (hpr : ∀ u, IsMonHom (pr u))
    {L : LB Q.left} (hL : L.IsLB) (W : Matrix (Fin n) (Fin n) ℤ)
    (hW : LBIso L (LB.LinComb P (K := Fin n × Fin n) (fun uv => (lift (pr uv.1) (pr uv.2)).left)
      (fun uv => W uv.1 uv.2)))
    (m : Matrix (Fin n) (Fin n) ℤ) (α : Q ⟶ Q) (hα : ∀ u, α ≫ pr u = (List.ofFn fun v => pr v ^ m u v).prod) :
    ((W + W.transpose) * m = W → LBIso L (cubeLB Q ![𝟙 Q, α] L)) ∧
      ∀ (m' : Matrix (Fin n) (Fin n) ℤ) (α' : Q ⟶ Q), (∀ u, α' ≫ pr u = (List.ofFn fun v => pr v ^ m' u v).prod) →
        m.transpose * (W + W.transpose) = (W + W.transpose) * m' →
        LBIso (cubeLB Q ![fst Q Q ≫ α, snd Q Q] L) (cubeLB Q ![fst Q Q, snd Q Q ≫ α'] L) := by
  refine ⟨fun hm => ?_, fun m' α' hα' hm' => ?_⟩
  · obtain ⟨β, hpt, hcube⟩ := exists_form hP hs Q (hb Q) pr hpr hL W hW
    have hc : (cubeLB Q ![𝟙 Q, α] L).IsLB := LB.isLB_linComb hL _ _
    refine (cls_eq_iff hL hc).1 ?_
    have e0 := hpt (𝟙 Q)
    rw [Over.id_left, pull_id] at e0
    have hY := ofMul_comp_matrix pr m α hα (𝟙 Q)
    have hR := form_right β (W + W.transpose) m (fun u => Additive.ofMul (pr u)) (fun u => Additive.ofMul (pr u))
    simp only [Category.id_comp] at e0 hY
    rw [e0, hcube (𝟙 Q) α hc]
    simp only [Category.id_comp]
    rw [hY, hR, hm]
  · obtain ⟨β, -, hcube⟩ := exists_form hP hs (Q ⊗ Q) (hb (Q ⊗ Q)) pr hpr hL W hW
    have h1 : (cubeLB Q ![fst Q Q ≫ α, snd Q Q] L).IsLB := LB.isLB_linComb hL _ _
    have h2 : (cubeLB Q ![fst Q Q, snd Q Q ≫ α'] L).IsLB := LB.isLB_linComb hL _ _
    refine (cls_eq_iff h1 h2).1 ?_
    have hl := form_left β (W + W.transpose) m (fun u => Additive.ofMul (fst Q Q ≫ pr u))
      (fun u => Additive.ofMul (snd Q Q ≫ pr u))
    have hr := form_right β (W + W.transpose) m' (fun u => Additive.ofMul (fst Q Q ≫ pr u))
      (fun u => Additive.ofMul (snd Q Q ≫ pr u))
    rw [hcube _ _ h1, hcube _ _ h2, ofMul_comp_matrix pr m α hα (fst Q Q), ofMul_comp_matrix pr m' α' hα' (snd Q Q), hl, hr, hm']
end GlobalTheory.PowerAdjoint
