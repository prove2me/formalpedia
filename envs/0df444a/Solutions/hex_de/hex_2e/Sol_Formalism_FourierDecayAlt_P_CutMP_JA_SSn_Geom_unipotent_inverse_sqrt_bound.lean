-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.unipotent_inverse_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:30.873878+00:00
-- url     : https://prove2.me/submissions/5efc77d9-ba2c-44e1-96c9-19fb60913950

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_8c.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomInvSqrt
import Theorems.hex_ca.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_PhiS_cd__cab86c
import Theorems.hex_3c.hex_27.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_PhiS_bound
import Theorems.hex_1e.hex_2f.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_poly_H
import Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_congr
import Theorems.hex_d5.hex_16.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_fdb
import Theorems.hex_5c.hex_64.Thm_Formalism_FourierDecayAlt_P_poly_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ContDiff Topology
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution : UBLInvSqrt := by
  intro k r d P hP S hSG c hc hSc n
  obtain ⟨hPcd, -⟩ := poly_adm (n := n) hP
  obtain ⟨M, hM⟩ := poly_H hP n
  have hU : UBL (fun g => PhiS c (P g)) S n 0 d :=
    ubl_fdb P hPcd S hSG {w : ℂ | c ≤ w.re} hSc d n M hM (PhiS c) (PhiS_cd hc) (PhiS_bound hc)
  refine ubl_congr (V := P ⁻¹' {w : ℂ | c / 2 < w.re}) ?_ ?_ hSG ?_ hU
  · exact (isOpen_lt continuous_const Complex.continuous_re).preimage hPcd.continuous
  · intro g hg
    have h := hSc g hg
    show c / 2 < (P g).re
    linarith
  · intro g _ hg
    have hg' : c / 2 < (P g).re := hg
    have hc4 : 0 < c / 4 := by positivity
    have h1 : 1 ≤ ((P g).re - c / 4) / (c / 4) := by
      rw [le_div_iff₀ hc4]
      linarith
    show (((Real.sqrt (P g).re)⁻¹ : ℝ) : ℂ) = PhiS c (P g)
    rw [PhiS, phiS, sc, Real.smoothTransition.one_of_one_le h1, one_mul]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
