-- Prove2me | solution 1 for GlobalTheory.OrbitSep.exists_neatPrime_unipAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:17.317772+00:00
-- url     : https://prove2.me/submissions/b1f625b6-663f-491e-94f3-ac07d85aa473

import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_c6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeatPrimeLevelAutSubgroupUnipotent
import Theorems.hex_15.hex_02.Thm_GlobalTheory_OrbitSep_UnipPrime_exists_plOver
import Theorems.hex_c7.hex_ec.Thm_GlobalTheory_OrbitSep_UnipPrime_neat_typePrime
import Theorems.hex_5f.hex_e0.Thm_GlobalTheory_OrbitSep_UnipPrime_unipAt_of_unitri
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_OrbitSep_UnipPrime_exists_index
import Theorems.hex_97.hex_bb.Thm_GlobalTheory_CompIdem_exists_index
import Theorems.hex_da.hex_10.Thm_GlobalTheory_EllipticHom_exists_index
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_75.hex_91.Thm_GlobalTheory_PeriodCoord_exists_index
import Theorems.hex_b6.hex_fd.Thm_GlobalTheory_TorsionSections_exists_index
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open GlobalTheory.OrbitSep.UnipPrime GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
namespace GlobalTheory.OrbitSep
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H), D.host.g 0 * D.host.g 1 ∣ l.M → (∀ k, Dw.p + Dw.q + 1 < D.host.g k) → ∀ (fr : TypeFrame Dw l) (S : Subgroup (LevelAut Dw l)), (S = grpHR fr ∨ ∃ k, S = grpGHR fr k) → ∃ (I : Ideal (𝓞 D.host.E)) (g : ℕ), NeatPrime I g (Dw.p + Dw.q) ∧ l.Mb ≤ I ∧ ∀ γ ∈ S, UnipAt I γ := by
  intro D H Dw l hM hg fr S hS
  obtain ⟨j, hj⟩ := exists_index fr S hS
  obtain ⟨w⟩ := exists_plOver (D := D) j
  let v : Sq D.host := ⟨j, w⟩
  obtain ⟨hN, -⟩ := neat_typePrime (Dw := Dw) hM hg v
  exact ⟨typePrime l v, D.host.g v.1, hN, le_sup_left, fun γ hγ => unipAt_of_unitri fr γ v (hj γ hγ v rfl)⟩
end GlobalTheory.OrbitSep
