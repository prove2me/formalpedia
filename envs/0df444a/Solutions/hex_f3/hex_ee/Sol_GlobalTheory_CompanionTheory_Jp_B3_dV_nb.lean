-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.B3.dV_nb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:27:39.593789+00:00
-- url     : https://prove2.me/submissions/1c02c407-46e7-4bac-9d73-a7bc65b21bad

import Mathlib
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_b0.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetUpperTriangularBlock
import Theorems.hex_bd.hex_3d.Thm_GlobalTheory_CompanionTheory_Jp_B3_det_upper_triangular_block
import Theorems.hex_19.hex_ea.Thm_GlobalTheory_LocIntw_matR_adele
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.B3
variable {D : D7} {n : ℕ} {v : Pl D}
namespace GlobalTheory.CompanionTheory.Jp.B3
theorem _root_.solution (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) {nb : hermA D n → G D n} (hnb : IsNMap nb) (x : hermA D n) :
    dV τ (proj D.sp.cm.sig (Jst D n) v (nb x)) = 1 := by
  have h : GlobalTheory.LocIntw.matR _ D.sp.cm.sig (proj D.sp.cm.sig (Jst D n) v (nb x)) = _ :=
    GlobalTheory.LocIntw.matR_mapH (evFin D.host.F v) (nb x)
  rw [dV, h, GlobalTheory.LocIntw.matR_adele, hnb x, GlobalTheory.LocIntw.blockMatrix_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _), det_upper_triangular_block, Matrix.det_one, mul_one, map_one]
end GlobalTheory.CompanionTheory.Jp.B3
