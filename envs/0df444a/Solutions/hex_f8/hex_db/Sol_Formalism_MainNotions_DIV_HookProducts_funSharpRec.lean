-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.funSharpRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:16.263937+00:00
-- url     : https://prove2.me/submissions/ede7ef7d-4510-4d97-aaa6-56a64759d757

import Mathlib
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_55.hex_3a.Def_Formalism_SharpRestriction_Divisibility_HookProducts_NormAtEqSqrtMajAt
import Definitions.hex_76.hex_38.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LambdaZeroLeFourB
import Definitions.hex_3a.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_SharpFunctionalBoundFamily
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_cf.hex_44.Thm_Formalism_L2_DIV_meanEmb_eq_meanLog
import Theorems.hex_87.hex_fa.Thm_Formalism_MainNotions_DIV_HookProducts_FunSharp_muMax_tie
import Theorems.hex_99.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_level
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.MainNotions
namespace Formalism.MainNotions.DIV.HookProducts
theorem _root_.solution : FunSharpRec := by
  intro D X0 Y Bs Df0 Df1 Dc Sp N P eRR0 hRR hkap C hδ hT
  have hmu : X0.principalHermitianLattice.muMax = P.base.muMaxRR := by
    unfold Formalism.BasicNotions.BaseLevelRowSide.principalHermitianLattice Formalism.L2.Indef.IndefData.muMaxRR
    exact (Formalism.MainNotions.DIV.HookProducts.FunSharp.muMax_tie X0.s.RR P.base.RR P.base.XE eRR0 hRR.lat hRR.metric).symm
  have hf0 : P.base.muMaxRR ≤ N.hh - meanLog P.base.κ := P.extra.fun0
  have h1 := (hT hδ (N.hh - meanLog P.base.κ) (hmu ▸ hf0)).1
  have hκ : meanE D (fun e => Real.log (Y.kapR e)) = meanLog P.base.κ := by
    rw [P.extra.level.2.1]
    exact meanEmb_eq_meanLog P.cols.κ _ (fun σ => by rw [hkap σ])
  linarith
end Formalism.MainNotions.DIV.HookProducts
