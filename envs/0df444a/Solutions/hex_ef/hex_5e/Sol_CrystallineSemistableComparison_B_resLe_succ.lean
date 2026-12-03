-- Prove2me | solution 1 for CrystallineSemistableComparison.B.resLe_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:20.137165+00:00
-- url     : https://prove2.me/submissions/ebcb4c1d-dc96-4874-9968-64f795f97a4e

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_0a.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FResLe
import Theorems.hex_5c.hex_51.Thm_CrystallineSemistableComparison_B_resLe_cls_zero
import Theorems.hex_e8.hex_f9.Thm_CrystallineSemistableComparison_B_resLe_cls_smul
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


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
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R))
    (n : ℕ) (hK : ExactUpTo (1 : R) (K.d n) (K.d (n + 1))) (s : R) :
    UpTo s (φ.mapH (n + 1)) ↔ ExactUpTo s (L.d n) (L.d (n + 1)) := by
  have hz : ∀ x : K.H (n + 1), x = 0 := by
    intro x
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K (n + 1)).1 x
    obtain ⟨b, hb⟩ := hK a ha
    exact resLe_cls_zero K (n + 1) a ha ⟨b, by rw [hb, one_smul]⟩
  constructor
  · rintro ⟨-, hs⟩ y hy
    obtain ⟨x, hx⟩ := hs (L.cls y hy)
    rw [hz x, map_zero] at hx
    have hy' : L.d (n + 1) (s • y) = 0 := by rw [map_smul, hy, smul_zero]
    rw [← resLe_cls_smul L (n + 1) s y hy hy'] at hx
    have : s • y ∈ L.B (n + 1) := ((CrystallineSemistableComparison.P.cls_surj L (n + 1)).2.1 _ hy').1 hx.symm
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc⟩
  · intro h
    refine ⟨fun x _ => by rw [hz x, smul_zero], fun y => ⟨0, ?_⟩⟩
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L (n + 1)).1 y
    have hb' : L.d (n + 1) (s • b) = 0 := by rw [map_smul, hb, smul_zero]
    obtain ⟨c, hc⟩ := h b hb
    rw [map_zero, ← resLe_cls_smul L (n + 1) s b hb hb']
    exact (resLe_cls_zero L (n + 1) _ hb' ⟨c, hc⟩).symm
end CrystallineSemistableComparison.B
