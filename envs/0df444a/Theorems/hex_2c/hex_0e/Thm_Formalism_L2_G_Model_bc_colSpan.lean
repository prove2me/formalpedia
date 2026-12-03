-- Prove2me | Theorems.hex_2c.hex_0e.Thm_Formalism_L2_G_Model_bc_colSpan
-- name    : Formalism.L2.G.Model.bc_colSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:26.63252+00:00
-- url     : https://prove2.me/theorems/2c0ec137-6db0-5d13-9183-4605f8ac25df
-- title:
--   Model: bc col Span
-- statement:
--   The Model construction uses the bc col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/NablaLTwEqMap.lean#L210-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/NablaLTwEqMap.lean#L210-L217

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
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
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [IsDomain R'] [Field K']
  [Algebra R' K'] (φ : R →+* R') (φK : K →+* K')
  (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
include hφ

theorem Formalism.L2.G.Model.bc_colSpan {k : ℕ} (g : Matrix (Fin k) (Fin k) K) :
    BC (vecS φ φK hφ k) (colSpan R g) (colSpan R' (g.map φK)) := by sorry
