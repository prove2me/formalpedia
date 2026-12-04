-- Prove2me | Theorems.hex_3e.hex_11.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__mulVec_supp_c3e9e2a30cec
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__mulVec_supp_c3e9e2a30cec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:27:53.222151+00:00
-- url     : https://prove2.me/theorems/3e114279-3b7b-5646-be0d-0a7ff988ed98
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf Bf  mul Vec supp c3e9e2a30cec: P2 M Formalism L2 SG Pf Slab NDense Pf Bf  mul Vec supp c3e9e2a30cec
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf Bf  mul Vec supp c3e9e2a30cec construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf Bf  mul Vec supp c3e9e2a30cec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L78-L91

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__mulVec_supp_c3e9e2a30cec (S : Set (Fin D.R.rS)) {y : VA X.B.I}
    (hy : y ∈ Submodule.span (RA X) ((fun b => incl X.B.I (X.eR b)) '' S)) :
    ∀ k, k ∉ Sum.inl '' S → (Bf' X *ᵥ y) k = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«Bf'_mulVec_supp» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__mulVec_supp_c3e9e2a30cec
