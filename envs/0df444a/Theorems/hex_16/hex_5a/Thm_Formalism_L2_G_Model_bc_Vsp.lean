-- Prove2me | Theorems.hex_16.hex_5a.Thm_Formalism_L2_G_Model_bc_Vsp
-- name    : Formalism.L2.G.Model.bc_Vsp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:16.340743+00:00
-- url     : https://prove2.me/theorems/165a0150-90e8-4e18-af38-be1846969790
-- title:
--   Model: bc Vsp
-- statement:
--   The Model construction uses the bc Vsp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L194-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LPBase.lean#L194-L201

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {W Qq O Kf O' Kf' : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [Field Kf] [Algebra O Kf]
  [CommRing O'] [IsDomain O'] [Field Kf'] [Algebra O' Kf']
  (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (φ : O →+* O') (φK : Kf →+* Kf')
  (hφ : ∀ x : O, φK (algebraMap O Kf x) = algebraMap O' Kf' (φ x))

theorem Formalism.L2.G.Model.bc_Vsp {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant lam0) :
    BC (MvPolynomial.map φK) (Vsp Kf lam0) (Vsp Kf' lam0) := by sorry
