-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:49.151489+00:00
-- url     : https://prove2.me/submissions/d248a298-fcb0-4ddc-8353-8fe9eea657fa

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_59.hex_72.Thm_CrystallineSemistableComparison_B_cl_bij
import Theorems.hex_50.hex_c1.Thm_CrystallineSemistableComparison_B_cl_dvd
import Theorems.hex_75.hex_a4.Thm_CrystallineSemistableComparison_B_cl_mm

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
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)
variable {G} {M : Type w'} [AddCommGroup M] [Module R M]
open CrystallineSemistableComparison.B.ClD
variable (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (k : Fin m) (S : NE m) (x : G.obj S) (hx : (G.map (leIns k S)).hom x = 0) :
    ∃ N : ℕ, D.ρ S (D.f k ^ N) x = 0 := by
  obtain ⟨n, x0, hx0⟩ := D.surj S x
  have h1 : D.ε (ins k S) x0 = 0 := by
    rw [← D.hε S (ins k S) (leIns k S), ← hx0, D.hρ, hx, map_zero]
  obtain ⟨N, hN⟩ := D.ker _ x0 h1
  have hN' : D.ρ₀ ((∏ j ∈ insert k S.1, D.f j) ^ N) x0 = 0 := hN
  obtain ⟨c, hc⟩ := cl_dvd D.f k S.1
  have bS := cl_bij (D.ρ S) D.f S.1 (D.unit S) (N + n)
  refine ⟨N, bS.1 ?_⟩
  have e : (∏ j ∈ S.1, D.f j) ^ (N + n) * D.f k ^ N =
      c ^ N * (∏ j ∈ insert k S.1, D.f j) ^ N * (∏ j ∈ S.1, D.f j) ^ n := by
    rw [← mul_pow, ← hc]; ring
  rw [map_zero, cl_mm, e, ← cl_mm, hx0, ← cl_mm, ← D.ερ, hN', map_zero, map_zero]
end CrystallineSemistableComparison.B.ClD
