-- Prove2me | Theorems.hex_0d.hex_76.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_int
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:25:58.604236+00:00
-- url     : https://prove2.me/theorems/0d76614d-c6c2-5588-96b6-b2abe48bb6b9
-- title:
--   Levi Elt Pf: Mk int
-- statement:
--   The Levi Elt Pf construction uses the Mk int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L243-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviElt.lean#L243-L256

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
variable (u : D.what₂.Word)
variable {η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} {b d : Fin D.R.k → VA X.B.I}

theorem Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_int (hb : ∀ i, b i ∈ X.B.I.Lf) (hd : ∀ i, d i ∈ X.B.I.Lf)
    (Xm Ym : Matrix (Fin D.R.k) (Fin D.R.k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F))
    (hX : ∀ i j, Xm i j ∈ IntAf X.B.I.F X.B.I.E) (hY : ∀ i j, Ym i j ∈ IntAf X.B.I.F X.B.I.E)
    {y : VA X.B.I} (hy : y ∈ X.B.I.Lf) : Mk X.B.I b d Xm Ym *ᵥ y ∈ X.B.I.Lf := by sorry
