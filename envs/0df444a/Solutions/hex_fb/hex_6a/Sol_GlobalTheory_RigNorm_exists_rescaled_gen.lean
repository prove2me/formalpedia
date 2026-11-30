-- Prove2me | solution 1 for GlobalTheory.RigNorm.exists_rescaled_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:54:03.113213+00:00
-- url     : https://prove2.me/submissions/649d074c-0922-466f-aafc-0bb7803d9632

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
import Theorems.hex_f3.hex_34.Thm_GlobalTheory_RigNorm_glue_units
import Theorems.hex_cf.hex_d8.Thm_GlobalTheory_RigNorm_val_res
import Theorems.hex_01.hex_25.Thm_GlobalTheory_RigNorm_val_pullU
import Theorems.hex_9e.hex_ca.Thm_GlobalTheory_RigNorm_res_res
import Theorems.hex_5d.hex_87.Thm_GlobalTheory_RigNorm_appLE_res
import Theorems.hex_eb.hex_29.Thm_GlobalTheory_RigNorm_res_appLE
import Theorems.hex_23.hex_cb.Thm_GlobalTheory_RigNorm_appLE_app
import Theorems.hex_fd.hex_e7.Thm_P2M_GlobalTheory_RigNorm_appLE_congr__f0b7b3c45a4d
import Theorems.hex_fe.hex_66.Thm_P2M_GlobalTheory_RigNorm_id_appLE__4b92b4b87639
import Theorems.hex_12.hex_fb.Thm_GlobalTheory_RigNorm_alg
import Theorems.hex_91.hex_ae.Thm_GlobalTheory_RigNorm_pre_mono
import Theorems.hex_e3.hex_38.Thm_GlobalTheory_RigNorm_pre_inf
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_RigNorm_pull_rel
import Theorems.hex_41.hex_10.Thm_GlobalTheory_RigNorm_div_rel
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace
namespace GlobalTheory.RigNorm
theorem _root_.solution : ∀ {T X Z₀ Z₁ Z₂ : Scheme.{0}} (L : LB Z₁) (M : LB Z₂) (f : X ⟶ Z₁) (g : X ⟶ Z₂) (eL : Z₀ ⟶ Z₁) (eM : Z₀ ⟶ Z₂) (t : T ⟶ Z₀) (z : T ⟶ X) (π : X ⟶ T) (k : ℕ) (eA : LB.Gen (L.pull eL)) (eB : LB.Gen (M.pull eM)) (α₀ : LB.Gen (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ)))), L.IsLB → M.IsLB → eA.IsGen → eB.IsGen → α₀.IsGen → z ≫ π = 𝟙 T → z ≫ f = t ≫ eL → z ≫ g = t ≫ eM → ∃ α : LB.Gen (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))), α.IsGen ∧ ∀ p : (Fin 1 → M.ι) × (Fin 1 → L.ι), (z.appLE ((LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p) (z ⁻¹ᵁ (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p ⊓ t ⁻¹ᵁ LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0) ⊓ t ⁻¹ᵁ LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)) (inf_le_left.trans inf_le_left)).hom (α.s p).val * ((t.appLE (LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0)) (z ⁻¹ᵁ (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p ⊓ t ⁻¹ᵁ LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0) ⊓ t ⁻¹ᵁ LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)) (inf_le_left.trans inf_le_right)).hom (eA.s (fun _ => p.2 0)).val) ^ k = ((t.appLE (LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)) (z ⁻¹ᵁ (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p ⊓ t ⁻¹ᵁ LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0) ⊓ t ⁻¹ᵁ LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)) inf_le_right).hom (eB.s (fun _ => p.1 0)).val) ^ k := by
  intro T X Z₀ Z₁ Z₂ L M f g eL eM t z π k eA eB α₀ hL hM hA hB hα hzπ hzf hzg
  obtain ⟨sA, hsA⟩ : ∃ s : ∀ i : L.ι, Γ(Z₀, LB.wchart L (fun _ : PUnit => eL) (fun _ => i))ˣ, s = fun i => eA.s (fun _ => i) := ⟨_, rfl⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ∀ i : M.ι, Γ(Z₀, LB.wchart M (fun _ : PUnit => eM) (fun _ => i))ˣ, s = fun i => eB.s (fun _ => i) := ⟨_, rfl⟩
  obtain ⟨sα, hsα⟩ : ∃ s : ∀ p : (Fin 1 → M.ι) × (Fin 1 → L.ι), Γ(X, (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2))ˣ, s = fun p => α₀.s p :=
    ⟨_, rfl⟩
  let Wo : (Fin 1 → M.ι) × (Fin 1 → L.ι) → T.Opens := fun p =>
    z ⁻¹ᵁ (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p ⊓ t ⁻¹ᵁ LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0) ⊓ t ⁻¹ᵁ LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)
  have hDU : ∀ p : (Fin 1 → M.ι) × (Fin 1 → L.ι), (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p = (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) := fun _ => rfl
  let a : ∀ p, Γ(T, Wo p)ˣ := fun p =>
    Units.map (z.appLE (LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) (Wo p) ((inf_le_left.trans inf_le_left).trans (pre_mono z (hDU p).le))).hom.toMonoidHom (sα p)
  let A : ∀ p, Γ(T, Wo p)ˣ := fun p =>
    Units.map (t.appLE (LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0)) (Wo p) (inf_le_left.trans inf_le_right)).hom.toMonoidHom (sA (p.2 0))
  let B : ∀ p, Γ(T, Wo p)ˣ := fun p =>
    Units.map (t.appLE (LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0)) (Wo p) inf_le_right).hom.toMonoidHom (sB (p.1 0))
  let u : ∀ p, Γ(T, Wo p)ˣ := fun p => B p ^ k * (a p * A p ^ k)⁻¹
  have hcov : ∀ x : T, ∃ p, x ∈ Wo p := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show eL (t x) ∈ ⨆ i, L.U i by rw [hL.cover]; trivial)
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (show eM (t x) ∈ ⨆ j, M.U j by rw [hM.cover]; trivial)
    have hf : f (z x) = eL (t x) := by rw [← Scheme.Hom.comp_apply, hzf, Scheme.Hom.comp_apply]
    have hg : g (z x) = eM (t x) := by rw [← Scheme.Hom.comp_apply, hzg, Scheme.Hom.comp_apply]
    refine ⟨(fun _ => j, fun _ => i), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · exact Set.mem_iInter.2 fun _ => show g (z x) ∈ M.U j by rw [hg]; exact hj
    · exact Set.mem_iInter.2 fun _ => show f (z x) ∈ L.U i by rw [hf]; exact hi
    · exact Set.mem_iInter.2 fun _ => hi
    · exact Set.mem_iInter.2 fun _ => hj
  have hcomp : ∀ p q, res (inf_le_left : Wo p ⊓ Wo q ≤ Wo p) (u p) =
      res (inf_le_right : Wo p ⊓ Wo q ≤ Wo q) (u q) := by
    intro p q
    have eV : Wo p ⊓ Wo q ≤ z ⁻¹ᵁ ((LB.wchart M (fun _ : Fin 1 => g) p.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) p.2) ⊓ (LB.wchart M (fun _ : Fin 1 => g) q.1 ⊓ LB.wchart L (fun _ : Fin 1 => f) q.2)) := (inf_le_inf ((inf_le_left.trans inf_le_left).trans (pre_mono z (hDU p).le))
      ((inf_le_left.trans inf_le_left).trans (pre_mono z (hDU q).le))).trans (pre_inf z _ _)
    have eVA : Wo p ⊓ Wo q ≤ t ⁻¹ᵁ (LB.wchart L (fun _ : PUnit => eL) (fun _ => p.2 0) ⊓ LB.wchart L (fun _ : PUnit => eL) (fun _ => q.2 0)) := (inf_le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans (pre_inf t _ _)
    have eVB : Wo p ⊓ Wo q ≤ t ⁻¹ᵁ (LB.wchart M (fun _ : PUnit => eM) (fun _ => p.1 0) ⊓ LB.wchart M (fun _ : PUnit => eM) (fun _ => q.1 0)) := (inf_le_inf inf_le_right inf_le_right).trans (pre_inf t _ _)
    have ra := congrArg (z.appLE _ _ eV).hom (div_rel L M f g k α₀ hα sα hsα p q)
    have rA := congrArg (t.appLE _ _ eVA).hom (pull_rel L eL eA hA sA hsA (p.2 0) (q.2 0))
    have rB := congrArg (t.appLE _ _ eVB).hom (pull_rel M eM eB hB sB hsB (p.1 0) (q.1 0))
    simp only [map_mul, map_pow, appLE_res, appLE_app, appLE_congr' hzf, appLE_congr' hzg] at ra rA rB
    simp only [u, map_mul, map_pow, map_inv]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_res, a, A, B, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, res_appLE]
    exact alg _ _ _ _ _ _ _ _ k rB rA ra
  obtain ⟨v, hv⟩ := glue_units Wo hcov u hcomp
  refine ⟨⟨fun p => res (show (LB.div (powPull M g (k : ℤ)) (powPull L f (k : ℤ))).U p ≤ π ⁻¹ᵁ ⊤ from fun _ _ => trivial) (pullU π ⊤ v) * α₀.s p⟩, ?_, ?_⟩
  · intro p q
    dsimp only
    simp only [map_mul, res_res, hα p q]
    exact mul_left_comm _ _ _
  · intro p
    have key : ((z ≫ π).appLE ⊤ (Wo p) (fun _ _ => trivial)).hom v.val = (u p).val := by
      have h1 := appLE_congr' hzπ (U := ⊤) (V := Wo p) (fun _ _ => trivial) v.val
      rw [id_appLE'] at h1
      exact h1.trans (congrArg Units.val (hv p))
    have hu := congrArg Units.val (inv_mul_cancel_right (B p ^ k) (a p * A p ^ k))
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hu
    dsimp only
    simp only [Units.val_mul, val_res, val_pullU, map_mul, appLE_res, appLE_app]
    rw [key, _root_.mul_assoc]
    subst hsA hsB hsα
    exact hu
end GlobalTheory.RigNorm
