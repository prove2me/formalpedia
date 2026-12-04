-- Prove2me | Theorems.hex_46.hex_c1.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_mulVec
-- name    : Formalism.L2.SG.Pf.KppFrameW.rep_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:04.458131+00:00
-- url     : https://prove2.me/theorems/46c17c2b-f73c-58a7-927c-8004aef8171d
-- title:
--   Kpp Frame W: rep mul Vec
-- statement:
--   The Kpp Frame W construction uses the rep mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L222-L228

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}

theorem Formalism.L2.SG.Pf.KppFrameW.rep_mulVec {x : I.Gf} (hx : x ∈ I.Kset) {r : ℕ} {u : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F}
    {v : Fin I.n → I.E ⊗[I.F] Af I.F} {a : Fin r → ZMod p} (h : RepV w p u v a) :
    RepV w p (fun j => I.fmat x *ᵥ u j) (I.fmat x *ᵥ v) a := by sorry
