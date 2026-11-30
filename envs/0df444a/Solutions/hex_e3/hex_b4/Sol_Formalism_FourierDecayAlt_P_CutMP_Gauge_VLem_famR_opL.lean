-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.famR_opL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:00:44.136195+00:00
-- url     : https://prove2.me/submissions/b9c06267-86ae-4544-a046-5d6c0729303b

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_3a.hex_b9.Thm_Formalism_FourierDecayAlt_P_family_operators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {Dc : (Fin P.r → ℂ) → Set (Q.Mx P.k P.r)}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution {Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)} (hΦ : FamR P Bs Dc Φ) (a : Fin P.r) (j : Fin 6) :
    FamR P Bs Dc (Q.crd (opL a j) Φ) :=
  ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, Formalism.FourierDecayAlt.P.family_operators Wp Wq P.k P.r Bs.z Bs.z' Bs.π Bs.π' (Fin.last P.r) Dc Φ
    Bs.z_mem Bs.z'_mem hΦ.1 hΦ.2.2.2 a j⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
