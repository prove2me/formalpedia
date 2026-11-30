-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.exists_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:22:10.057671+00:00
-- url     : https://prove2.me/submissions/fb7a6c78-1ef1-41e7-b89a-3df7895f10b3

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_AmpleLocal_mem_reg_iff
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_AmpleLocal_reg_gs
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_AmpleLocal_reg_glue
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ
omit hγ
variable {ι : Type} {U : ι → Y.Opens} {G : ι → Fn Y} {N : ℕ} {κ : ι → P.ι} {c : Y → ι}
  (hκ : ∀ i, U i ≤ P.U (κ i)) (hc : ∀ y, y ∈ U (c y))
  (hg : ∀ i y, y ∈ U i → (gm (𝟙 Y) y _ (P.g (κ i) (κ (c y)))).val = G i y ^ N)
include hκ hc hg
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (hP : P.IsLB) {σ : Fn Y} (hσ : Sc U G ⊤ N σ) : ∃ s : LB.Sec P, sv (fun y => κ (c y)) s = σ := by
  have : ∀ k, (fun y => (gm (𝟙 Y) y _ (P.g k (κ (c y)))).val * σ y) ∈ Reg (P.U k) := fun k =>
    reg_glue fun z hz => ⟨P.U k ⊓ U (c z), ⟨hz, hc z⟩, reg_congr
      (mul_mem (reg_mono (inf_le_inf_left _ (hκ _)) (reg_gs (𝟙 Y) _ (P.g k (κ (c z))).val))
        (reg_mono (le_inf le_top inf_le_right) (hσ (c z)))) fun y hy => by
      show gs (𝟙 Y) y _ (P.g k (κ (c z))).val * (G (c z) y ^ N * σ y) = _
      rw [gs_unit (𝟙 Y) y (P.U k ⊓ P.U (κ (c z))) ⟨hy.1, hκ _ hy.2⟩, ← hg _ y hy.2, ← mul_assoc, ← Units.val_mul,
        gm_cocycle hP (𝟙 Y) y hy.1 (hκ _ hy.2) (hκ _ (hc y))]⟩
  choose f hf using fun k => mem_reg_iff.1 (this k)
  refine ⟨⟨f, fun k k' => fn_ext fun y hy => ?_⟩, funext fun y => ?_⟩
  · have hm : (𝟙 Y : Y ⟶ Y) y ∈ P.U k ⊓ P.U k' := hy
    rw [gs_res _ y _ hm, gs_mul _ y _ hm, gs_res _ y _ hm, gs_unit _ y _ hm, hf k y hy.1, hf k' y hy.2,
      ← mul_assoc, ← Units.val_mul, gm_cocycle hP (𝟙 Y) y hy.1 hy.2 (hκ _ (hc y))]
  · refine (hf _ y (hκ _ (hc y))).trans ?_
    rw [gm_self hP (𝟙 Y) y (hκ _ (hc y)), Units.val_one, one_mul]
end GlobalTheory.AmpleLocal
