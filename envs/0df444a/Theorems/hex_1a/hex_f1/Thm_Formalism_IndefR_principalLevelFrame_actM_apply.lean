-- Prove2me | Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
-- name    : Formalism.IndefR.principalLevelFrame.actM_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:35:20.327387+00:00
-- url     : https://prove2.me/theorems/1af12179-6439-438f-93df-9a590002eb18
-- title:
--   principal Level Frame: act M apply
-- statement:
--   The principal Level Frame construction uses the act M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjSubConjSub.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjSubConjSub.lean#L142-L143

import Definitions.hex_e3.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNormal
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c7.hex_7d.Def_Formalism_LocalToGlobal_Columns_MtRowRep
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))

theorem Formalism.IndefR.principalLevelFrame.actM_apply (P : RowPsi V n) (M : Mult.DSModel V Sp) (h : Formalism.AUTREP.GAf D.host.E n) (T : Mult.MMap M) (v : M.Vec)
    (g : GA D V) : actM P M h T v g = T v (g * P.ψ h) := by sorry
