-- Prove2me | Theorems.hex_27.hex_68.Thm_OAI_TriangularHilbert_Heat_hardPairing_le
-- name    : OAI.TriangularHilbert.Heat.hardPairing_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T02:28:39.173142+00:00
-- url     : https://prove2.me/theorems/27685692-ab00-42e0-93a1-95f5504045ef
-- title:
--   The sharply truncated cyclic pairing on a grid is bounded
-- statement:
--   These notions belong to a heat-flow proof that the maximally truncated triangular Hilbert transform maps $L^3\times L^3$ to $L^{3/2}$. After a change of variables the problem becomes a cyclic trilinear form $\sum_{i,j,k}A^{(0)}_{ij}A^{(1)}_{jk}A^{(2)}_{ki}\,K(u_i+u_j+u_k)$ over a finite grid, controlled by matrix energies of the form $\operatorname{tr}P^{3/2}$. The grid is a finite set $D\subset\mathbb Z$ with positions $u_m=hm$, $\mathrm{arrayCubic}(A,h)=\sum_v\sum_{i,j}h^2|A_v(i,j)|^3$, and the discrete cyclic pairing with entry-dependent kernels $K_{ij}$ is $\sum_{i,j,k}h^3A_0(i,j)A_1(j,k)A_2(k,i)K_{ij}(u_i+u_j+u_k)$. Let $h>0$ and entrywise truncation radii $h\le r_{ij}\le R_{ij}$. With the hard kernels $K_{ij}=H_{r_{ij},R_{ij}}$, where $H_{r,R}(t)=\mathbf 1_{r<|t|\le R}/t$,
--   $$
--   \Bigl|\sum_{i,j,k}h^3A_0(i,j)A_1(j,k)A_2(k,i)\,H_{r_{ij},R_{ij}}(u_i+u_j+u_k)\Bigr|\le C_{\mathrm{hard}}\,\mathrm{arrayCubic}(A,h).
--   $$
--
--   This is the discrete, linearized form of the maximally truncated triangular Hilbert transform estimate.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/TriangularHilbert/HardPairing.lean#L55-L85

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing

open OAI OAI.TriangularHilbert OAI.TriangularHilbert.Heat
open MatrixEnergy MeasureTheory
open scoped BigOperators

theorem OAI.TriangularHilbert.Heat.hardPairing_le (D : Finset ℤ) (A : Three → Matrix D D ℂ) {h : ℝ} (hh : 0 < h)
    (r R : Matrix D D ℝ) (hr : ∀ i j, h ≤ r i j) (hb : ∀ i j, r i j ≤ R i j) :
    ‖kernelPairing A h (fun m => h*(m:ℤ)) (fun i j => hardKernel (r i j) (R i j))‖ ≤
      hardPairingConstant*arrayCubic A h := by sorry
