-- Prove2me | Theorems.hex_13.hex_5d.Thm_UnitaryThetaMoves_movHom_inv_apply
-- name    : UnitaryThetaMoves.movHom_inv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:11:17.760486+00:00
-- url     : https://prove2.me/theorems/135dd1dd-5e57-5d13-8a5a-8e58eda1dfc5
-- title:
--   Unitary Theta Moves: mov Hom inv apply
-- statement:
--   The Unitary Theta Moves construction uses the mov Hom inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L162-L170

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix

theorem UnitaryThetaMoves.movHom_inv_apply {K : Type*} [Field K] {N N' : ℕ} (k : GL (Fin N) K) (k' : GL (Fin N') K)
    (x : Matrix (Fin N') (Fin N) K) : movHom K k⁻¹ k'⁻¹ (movHom K k k' x) = x := by sorry
