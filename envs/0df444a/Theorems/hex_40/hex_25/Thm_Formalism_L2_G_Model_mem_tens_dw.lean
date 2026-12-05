-- Prove2me | Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
-- name    : Formalism.L2.G.Model.mem_tens_dw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:50.239538+00:00
-- url     : https://prove2.me/theorems/40254374-f35d-5ac1-aee3-0a83a300f364
-- title:
--   Model: mem tens dw
-- statement:
--   The Model construction uses the mem tens dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L160-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L160-L184

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.mem_tens_dw (Kf : Type) [Field Kf] (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) :
    x ∈ tensorLat Kf Kf (fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m (d s) (vec s)))) ↔
      ∃ F ∈ Pol Kf (m + 1) d, x = Th0 Kf m vec F := by sorry
