-- Prove2me | Theorems.hex_2d.hex_ee.Thm_Formalism_L2_SG_DiamondFree_RamFunX_isProj_fixF
-- name    : Formalism.L2.SG.DiamondFree.RamFunX.isProj_fixF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:06:16.482568+00:00
-- url     : https://prove2.me/theorems/2dee05bd-aed7-5647-b811-a9b5f1599e48
-- title:
--   Ram Fun X: is Proj fix F
-- statement:
--   The Ram Fun X construction uses the is Proj fix F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/DiamondFree.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/DiamondFree.lean#L44-L53

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
variable [CharZero K]

theorem Formalism.L2.SG.DiamondFree.RamFunX.isProj_fixF (i : ι) :
    LinearMap.IsProj (fixF K G M i) (((Fintype.card (G i) : K)⁻¹) • nmF K M (G := G) i) := by sorry
