-- Prove2me | Theorems.hex_27.hex_a4.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_vec_continuousOn
-- name    : Formalism.FourierDecayAlt.P.GermFibreKernels.vec_continuousOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:39:20.940588+00:00
-- url     : https://prove2.me/theorems/27a49031-f43f-5e03-a707-e758f3ea002e
-- title:
--   Germ Fibre Kernels: vec continuous On
-- statement:
--   The Germ Fibre Kernels construction uses the vec continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermPartsCompactSupport.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermPartsCompactSupport.lean#L33-L63

import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Definitions.hex_69.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FmSmulLeft
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_64.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLoc
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermFibreKernels
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Formalism.FourierDecayAlt.P.GermRealisation Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.FourierDecayAlt.P.GermFibreKernels.vec_continuousOn {X : Type} [TopologicalSpace X] (k : C.LPt → C.LPt → ℂ) (Vec : C.LPt → H)
    (hV : ∀ P Q, k P Q = ⟪Vec P, Vec Q⟫_ℂ) (f : X → C.LPt) (U : Set X)
    (hk : ContinuousOn (fun cc : X × X => k (f cc.1) (f cc.2)) (U ×ˢ U)) :
    ContinuousOn (fun c => Vec (f c)) U := by sorry
