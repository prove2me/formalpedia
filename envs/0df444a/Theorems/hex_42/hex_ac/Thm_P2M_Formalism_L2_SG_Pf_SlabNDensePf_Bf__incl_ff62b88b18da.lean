-- Prove2me | Theorems.hex_42.hex_ac.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__incl_ff62b88b18da
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__incl_ff62b88b18da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:26:39.834159+00:00
-- url     : https://prove2.me/theorems/42ac8a3f-f1eb-5518-a24b-5d5fcd878018
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf Bf  incl ff62b88b18da: P2 M Formalism L2 SG Pf Slab NDense Pf Bf  incl ff62b88b18da
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf Bf  incl ff62b88b18da construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf Bf  incl ff62b88b18da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L29-L30

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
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

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__incl_ff62b88b18da (k : Kap X) : Bf' X *ᵥ incl X.B.I (bv X k) = Pi.single k 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«Bf'_incl» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__incl_ff62b88b18da
