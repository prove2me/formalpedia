-- Prove2me | Theorems.hex_43.hex_85.Thm_Formalism_L2_SG_PoincareInHH_Cut_gam_pow_eq_one
-- name    : Formalism.L2.SG.PoincareInHH.Cut.gam_pow_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:16:18.259628+00:00
-- url     : https://prove2.me/theorems/43859d8b-43c2-56b0-b3ca-0b3bdcdbf3d1
-- title:
--   Cut: gam pow eq one
-- statement:
--   The Cut construction uses the gam pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L375-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHFinOrd.lean#L375-L401

import Mathlib
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.gam_pow_eq_one (γ : X.B.I.GA) (hGF : γ ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)
    (δ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hincl : ∀ y, incl X.B.I (X.crd (δ y)) = X.B.I.fmat γ.2 *ᵥ incl X.B.I (X.crd y))
    (m : ℕ) (hδm : δ ^ m = 1) : γ ^ m = 1 := by sorry
