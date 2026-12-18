-- Prove2me | solution 1 for GlobalTheory.TwV.adj_maps_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:49:17.930658+00:00
-- url     : https://prove2.me/submissions/e5c84f81-b8fa-4162-b2ae-778578cf7dc5

import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StdHNatsmulRight
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_TwV_stdH_adj
import Theorems.hex_d0.hex_85.Thm_GlobalTheory_TwV_stdH_natsmul_left
import Theorems.hex_d4.hex_99.Thm_GlobalTheory_TwV_stdH_natsmul_right
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : ∀ (D : D7) {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (A : Matrix (Fin N') (Fin N) D.host.E) (s : ℕ), IsSDLat D.host.E N L → IsSDLat D.host.E N' L' → (∀ x ∈ L, (s : D.host.E) • (A *ᵥ x) ∈ L') → ∀ y ∈ L', (s : D.host.E) • ((A.map D.host.conj)ᵀ *ᵥ y) ∈ L := by
  intro D N N' L L' A s hL hL' hA y hy
  refine (hL.2.2 _).2 fun x hx => ?_
  rw [stdH_natsmul_right, stdH_adj, ← stdH_natsmul_left]
  exact (hL'.2.2 y).1 hy _ (hA x hx)
end GlobalTheory.TwV
