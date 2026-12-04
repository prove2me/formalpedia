-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:20:20.853303+00:00
-- url     : https://prove2.me/submissions/ed56c232-2b9f-4690-a607-8525549e3877

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_4d.hex_2a.Thm_CrystallineSemistableComparison_B_clAct_d
import Theorems.hex_f4.hex_87.Thm_CrystallineSemistableComparison_B_cl_unif
import Theorems.hex_75.hex_a4.Thm_CrystallineSemistableComparison_B_cl_mm
import Theorems.hex_40.hex_2f.Thm_CrystallineSemistableComparison_B_cl_res
import Theorems.hex_06.hex_e3.Thm_P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_ce.hex_a8.Thm_P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc
import Theorems.hex_43.hex_a3.Thm_P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d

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
open CrystallineSemistableComparison.B.ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (p : ℕ) (z : Cn G (p + 1)) (hz : d G (p + 1) z = 0) (k : Fin m) :
    ∃ n : ℕ, clAct G D.ρ (p + 1) (D.f k ^ n) z ∈ LinearMap.range (d G p) := by
  have hL := cl_res G k
  obtain ⟨y, hy⟩ := hL.2.2.2 p (clα G k (p + 1) z) (by rw [clα_d, hz, map_zero])
  rw [one_smul] at hy
  obtain ⟨N1, hN1⟩ := cl_unif (fun (s : ComposableArrows (NE m) p) n =>
      ∃ x, D.ρ (ins k _) (D.f k ^ n) (y s) = (G.map (leIns k (s.obj (Fin.last p)))).hom x)
    (fun s a b hab ⟨x, hx⟩ => ⟨D.ρ _ (D.f k ^ (b - a)) x, by
      rw [D.hρ, ← hx, cl_mm, ← pow_add, Nat.sub_add_cancel hab]⟩)
    (fun s => D.e1 k _ (y s))
  choose y'' hy'' using hN1
  have hyy : clAct (clL k ⋙ clU k ⋙ G) (fun S => D.ρ (ins k S)) p (D.f k ^ N1) y = clα G k p y'' := funext hy''
  have hw : ∀ s, (G.map (leIns k _)).hom ((clAct G D.ρ (p + 1) (D.f k ^ N1) z - d G p y'') s) = 0 := by
    intro s
    have : clα G k (p + 1) (clAct G D.ρ (p + 1) (D.f k ^ N1) z - d G p y'') = 0 := by
      rw [map_sub, act_α, ← hy, ← clα_d, ← hyy, clAct_d _ _ (D.hρL k), sub_self]
    exact congrFun this s
  obtain ⟨N2, hN2⟩ := cl_unif (fun (s : ComposableArrows (NE m) (p + 1)) n =>
      D.ρ _ (D.f k ^ n) ((clAct G D.ρ (p + 1) (D.f k ^ N1) z - d G p y'') s) = 0)
    (fun s a b hab hx => by
      rw [← Nat.sub_add_cancel hab, pow_add, ← cl_mm, hx, map_zero])
    (fun s => D.e2 k _ _ (hw s))
  refine ⟨N2 + N1, clAct G D.ρ p (D.f k ^ N2) y'', ?_⟩
  have h3 : clAct G D.ρ (p + 1) (D.f k ^ N2) (clAct G D.ρ (p + 1) (D.f k ^ N1) z - d G p y'') = 0 := funext hN2
  rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← map_mul, ← pow_add] at h3
  rw [clAct_d G D.ρ D.hρ, h3]
end CrystallineSemistableComparison.B.ClD
