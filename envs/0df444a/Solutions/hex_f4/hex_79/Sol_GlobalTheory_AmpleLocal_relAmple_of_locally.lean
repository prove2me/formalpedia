-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.relAmple_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:14.297156+00:00
-- url     : https://prove2.me/submissions/5bea52c0-6059-42e6-9d6b-910f3f49f1bc

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_43.hex_aa.Thm_GlobalTheory_AmpleLocal_glue_pack
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_AmpleLocal_mem_reg_iff
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_AmpleLocal_reg_gs
import Theorems.hex_64.hex_88.Thm_GlobalTheory_AmpleLocal_cst_apply
import Theorems.hex_6c.hex_c4.Thm_GlobalTheory_AmpleLocal_reg_cst
import Theorems.hex_5d.hex_99.Thm_GlobalTheory_AmpleLocal_gen_iff
import Theorems.hex_24.hex_64.Thm_GlobalTheory_AmpleLocal_loc_sv
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_AmpleLocal_ratio_iff
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_AmpleLocal_exists_sv
import Theorems.hex_22.hex_3e.Thm_GlobalTheory_AmpleLocal_gm_const
import Theorems.hex_1d.hex_26.Thm_GlobalTheory_AmpleLocal_pack_of_relAmple
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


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
namespace GlobalTheory.AmpleLocal
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) (L : LB A.left), L.IsLB → QuasiCompact A.hom →
    QuasiSeparated A.hom → (∀ s : S, ∃ (U : S.Opens) (_ : s ∈ U),
      RelAmple (Over.mk (A.hom ∣_ U)) (L.pull (A.hom ⁻¹ᵁ U).ι)) → RelAmple A L := by
  intro S A L hL _ _ H U hU
  have : IsAffine U := hU
  have : CompactSpace (A.hom ⁻¹ᵁ U).toScheme := QuasiCompact.compactSpace_of_compactSpace (A.hom ∣_ U)
  have : QuasiSeparatedSpace (A.hom ⁻¹ᵁ U).toScheme := quasiSeparatedSpace_of_quasiSeparated (A.hom ∣_ U)
  choose c hc using fun z : (A.hom ⁻¹ᵁ U).toScheme => exists_chart hL ((A.hom ⁻¹ᵁ U).ι z)
  let good : Set Γ(U.toScheme, ⊤) := {a | ∃ U₀ : S.Opens, U.toScheme.basicOpen a ≤ U.ι ⁻¹ᵁ U₀ ∧
    RelAmple (Over.mk (A.hom ∣_ U₀)) (L.pull (A.hom ⁻¹ᵁ U₀).ι)}
  have hspan : Ideal.span good = ⊤ := by
    rw [← (isAffineOpen_top U.toScheme).iSup_basicOpen_eq_self_iff, eq_top_iff]
    intro x _
    obtain ⟨U₀, hx, h₀⟩ := H (U.ι x)
    obtain ⟨a, ha, hxa⟩ := (isAffineOpen_top U.toScheme).exists_basicOpen_le (V := U.ι ⁻¹ᵁ U₀) ⟨x, hx⟩ trivial
    exact Opens.mem_iSup.2 ⟨⟨a, U₀, ha, h₀⟩, hxa⟩
  obtain ⟨t, ht, hspan'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose W hW hP using fun l : t => (ht l.2).elim fun U₀ h₀ => pack_of_relAmple A L U hU U₀ h₀.2 l.1 h₀.1 c hc
  have hcov : ∀ z, ∃ i, z ∈ (A.hom ⁻¹ᵁ U).ι ⁻¹ᵁ L.U i := fun z => ⟨c z, hc z⟩
  obtain ⟨N, hN, M, σ, hσ, cov, main⟩ := glue_pack hcov (fun _ _ => Units.isUnit _) (fun i j =>
      reg_congr (reg_gs (A.hom ⁻¹ᵁ U).ι _ (L.g i j).val) fun z hz => by
        show _ = (gm (A.hom ⁻¹ᵁ U).ι z _ (L.g i (c z))).val * Ring.inverse (gm (A.hom ⁻¹ᵁ U).ι z _ (L.g j (c z))).val
        rw [gs_unit _ z _ hz, Ring.inverse_unit, ← Units.val_mul, ← gm_cocycle hL _ z hz.1 hz.2 (hc z),
          mul_inv_cancel_right])
    (cst (A.hom ∣_ U)) (reg_cst _) (fun l : t => l.1) (by rw [Subtype.range_coe_subtype]; exact hspan') W hW hP
  let κ : L.ι → (powOver A L U N).ι := fun i _ => i
  have hκ : ∀ i, (A.hom ⁻¹ᵁ U).ι ⁻¹ᵁ L.U i ≤ (powOver A L U N).U (κ i) := fun i y hy => Set.mem_iInter.2 fun _ => hy
  have hγ : ∀ y, y ∈ (powOver A L U N).U (κ (c y)) := fun y => hκ _ (hc y)
  choose s hs using fun m => exists_sv hκ hc (fun i y hy => gm_const L _ N y _ _ hy (hc y))
    (ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB L hL _ _) (hσ m)
  have loc : ∀ m, IsLoc (nonzeroLocus (s m)) ⊤ (σ m) := fun m => hs m ▸ loc_sv hγ (s m)
  refine ⟨N, hN, M, s, top_le_iff.1 fun z _ => ?_, fun i => ⟨(main i _ (loc i)).1, ?_⟩⟩
  · obtain ⟨m, hm⟩ := cov z
    exact Opens.mem_iSup.2 ⟨m, (loc m z).2 ⟨trivial, hm⟩⟩
  · choose r hr using fun m => mem_reg_iff.1 (Sc.ratio hcov (fun _ _ => Units.isUnit _) (hσ m) (hσ i) (loc i))
    refine ⟨r, fun m => (ratio_iff hγ (s i) (s m) (r m)).2 (by rw [hs, hs]; exact hr m), ?_⟩
    exact (gen_iff _ r _ _ (fun x y hy => (gs_appLE _ _ _ _ (𝟙 _) y hy x).trans
      (by rw [Category.id_comp, cst_apply])) hr).1 (main i _ (loc i)).2
end GlobalTheory.AmpleLocal
