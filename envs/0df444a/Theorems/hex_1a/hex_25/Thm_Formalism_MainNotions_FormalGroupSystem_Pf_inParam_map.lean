-- Prove2me | Theorems.hex_1a.hex_25.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inParam_map
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.inParam_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:25:53.058618+00:00
-- url     : https://prove2.me/theorems/1a25b1dd-7930-54f9-8937-7c20bfc1cb7a
-- title:
--   Pf: in Param map
-- statement:
--   The Pf construction uses the in Param map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean#L99-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean#L99-L120

import Definitions.hex_0e.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntRPsubst
import Definitions.hex_09.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InParamMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.inParam_map {σ : Type} [Finite σ] (K1 : Type) [Field K1] [Algebra (K0 p) K1] [Algebra K1 K']
    [IsScalarTower (K0 p) K1 K'] (R1 : Subring K1) (R' : Subring K') (hR1 : ∀ x ∈ R1, algebraMap K1 K' x ∈ R')
    (U : MvPowerSeries σ K1) (hU : IntR R1 (inParamK p K1 U)) :
    IntR R' (inParamK p K' (MvPowerSeries.map (algebraMap K1 K') U)) := by sorry
