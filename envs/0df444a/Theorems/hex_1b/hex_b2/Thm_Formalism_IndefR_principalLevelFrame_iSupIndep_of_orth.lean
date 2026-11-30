-- Prove2me | Theorems.hex_1b.hex_b2.Thm_Formalism_IndefR_principalLevelFrame_iSupIndep_of_orth
-- name    : Formalism.IndefR.principalLevelFrame.iSupIndep_of_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:17.50075+00:00
-- url     : https://prove2.me/theorems/1bb261b5-221d-5ac5-8564-a16466759941
-- title:
--   principal Level Frame: i Sup Indep of orth
-- statement:
--   The principal Level Frame construction uses the i Sup Indep of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean#L42-L67

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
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
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem Formalism.IndefR.principalLevelFrame.iSupIndep_of_orth {C : Submodule ℂ A} {ip : A → A → ℂ} (hp : PeterssonHilbertSpace.IsHermPos C ip) {ι : Type}
    (W : ι → Submodule ℂ C) (horth : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ip x y = 0) : iSupIndep W := by sorry
