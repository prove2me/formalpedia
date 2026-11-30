-- Prove2me | Theorems.hex_25.hex_84.Thm_Formalism_L2_mem_heckeEig_iff
-- name    : Formalism.L2.mem_heckeEig_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:39.703528+00:00
-- url     : https://prove2.me/theorems/2584e027-7f7e-52e2-99f1-9768ced12c92
-- title:
--   L2: mem hecke Eig iff
-- statement:
--   The L2 construction uses the mem hecke Eig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L126-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L126-L170

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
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
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.mem_heckeEig_iff (i : D.nd.Loc) (x : D.nd.X i)
    (y : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)) :
    y ∈ heckeEig (D.nd.T i) (D.nd.act i) x ↔ ∀ v k, SplitOut D.nd i v → 1 ≤ k → k ≤ D.R.nV →
      ((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) y =
        algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) ((D.nd.hT i v k : D.nd.X i → D.nd.O i) x) • y := by sorry
