-- Prove2me | solution 1 for GlobalTheory.SatakeUnitDeterminantBasis.detB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:14:14.967159+00:00
-- url     : https://prove2.me/submissions/a124ad58-5206-4046-a692-ee0e6b938cf3

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_51.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormDetLatticeBasisEqDetIdealNormStatement
import Definitions.hex_8a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlace
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_T_padic_norm_det_lattice_basis_eq_det_ideal_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.SatakeUnitDeterminantBasis
namespace GlobalTheory.SatakeUnitDeterminantBasis
theorem _root_.solution : ∀ (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (O : GL3Theta.LiftObj D (D.chTw u μ)) (w : D.what₂.places.Pl) (T : GL3Columns.KFTie E O w), T.detB := by
  intro D Dx Tw E u μ O w T idl hp i hi c τ
  have hb := T.B_bas i hi c τ
  rw [O.dt_lat, hp.2.2.2.2]
  exact GlobalTheory.T.padic_norm_det_lattice_basis_eq_det_ideal_norm D _ (E.lam w) τ _ _ _ _ (O.lattice_integral_coordinates i) hb.1 hb.2.1 hb.2.2
end GlobalTheory.SatakeUnitDeterminantBasis
