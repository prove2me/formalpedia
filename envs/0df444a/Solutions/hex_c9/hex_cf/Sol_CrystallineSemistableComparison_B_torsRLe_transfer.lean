-- Prove2me | solution 1 for CrystallineSemistableComparison.B.torsRLe.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:43.748408+00:00
-- url     : https://prove2.me/submissions/02d1174f-5bfd-4333-a02f-24a35af21d3c

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
namespace torsRLe
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R))
    {M : Type v''} [AddCommGroup M] [Module R M] {ε : M →ₗ[R] K.X 0} {s s' : R} {n : ℕ}
    (h0 : InjUpTo s' (φ.mapH 0)) (hS : ∀ k ≤ n + 1, SurjUpTo s' (φ.mapH k)) (h : torsRLe K s n ε) :
    torsRLe L (s * s') n (φ.f 0 ∘ₗ ε) := by
  obtain ⟨c0, c1, c2, c3⟩ := h
  have cz : ∀ x, L.d 0 (φ.f 0 (ε x)) = 0 := fun x => by rw [φ.comm, c0, map_zero]
  refine ⟨cz, fun x hx => ?_, fun y hy => ?_, fun i hi y hy => ?_⟩
  · have hx' : φ.f 0 (ε x) = 0 := hx
    have e1 : φ.mapH 0 (K.cls (ε x) (c0 x)) = 0 := by
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 (ε x) (c0 x) (cz x), (CrystallineSemistableComparison.P.cls_surj L 0).2.1, hx']
      exact Submodule.zero_mem _
    have e2 := h0 _ e1
    have hs : K.d 0 (s' • ε x) = 0 := by rw [map_smul, c0, smul_zero]
    rw [← (CrystallineSemistableComparison.P.cls_surj K 0).2.2.2.2 s' (ε x) (c0 x) hs, (CrystallineSemistableComparison.P.cls_surj K 0).2.1] at e2
    have e3 : s' • ε x = 0 := (Submodule.mem_bot R).1 e2
    rw [← map_smul] at e3
    rw [mul_smul, c1 _ e3]
  · obtain ⟨z, hz⟩ := hS 0 (Nat.zero_le _) (L.cls y hy)
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K 0).1 z
    have hb : L.d 0 (φ.f 0 a) = 0 := by rw [φ.comm, ha, map_zero]
    have hsy : L.d 0 (s' • y) = 0 := by rw [map_smul, hy, smul_zero]
    rw [CrystallineSemistableComparison.P.mapH_cls φ 0 a ha hb, ← (CrystallineSemistableComparison.P.cls_surj L 0).2.2.2.2 s' y hy hsy,
      (CrystallineSemistableComparison.P.cls_surj L 0).2.2.1] at hz
    have e3 : φ.f 0 a = s' • y := sub_eq_zero.1 ((Submodule.mem_bot R).1 hz)
    obtain ⟨x, hx⟩ := c2 a ha
    refine ⟨x, ?_⟩
    change φ.f 0 (ε x) = _
    rw [hx, map_smul, e3, smul_smul]
  · obtain ⟨z, hz⟩ := hS (i + 1) (by omega) (L.cls y hy)
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K (i + 1)).1 z
    have hb : L.d (i + 1) (φ.f (i + 1) a) = 0 := by rw [φ.comm, ha, map_zero]
    have hsy : L.d (i + 1) (s' • y) = 0 := by rw [map_smul, hy, smul_zero]
    rw [CrystallineSemistableComparison.P.mapH_cls φ (i + 1) a ha hb, ← (CrystallineSemistableComparison.P.cls_surj L (i + 1)).2.2.2.2 s' y hy hsy,
      (CrystallineSemistableComparison.P.cls_surj L (i + 1)).2.2.1] at hz
    obtain ⟨b, hb'⟩ := hz
    obtain ⟨c, hc⟩ := c3 i hi a ha
    refine ⟨φ.f i c - s • b, ?_⟩
    rw [map_sub, map_smul, φ.comm, hc, map_smul, hb', smul_sub, sub_sub_cancel, smul_smul]
end torsRLe
end CrystallineSemistableComparison.B
