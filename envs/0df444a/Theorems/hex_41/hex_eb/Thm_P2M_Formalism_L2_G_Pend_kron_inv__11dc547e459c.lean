-- Prove2me | Theorems.hex_41.hex_eb.Thm_P2M_Formalism_L2_G_Pend_kron_inv__11dc547e459c
-- name    : P2M_Formalism_L2_G_Pend_kron_inv__11dc547e459c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:42.396123+00:00
-- url     : https://prove2.me/theorems/41eb1b24-e816-5f1b-812c-2451c3954c0d
-- title:
--   P2 M Formalism L2 G Pend kron inv  11dc547e459c: P2 M Formalism L2 G Pend kron inv  11dc547e459c
-- statement:
--   The P2 M Formalism L2 G Pend kron inv  11dc547e459c construction uses the P2 M Formalism L2 G Pend kron inv  11dc547e459c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L361-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L361-L363

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')

theorem P2M_Formalism_L2_G_Pend_kron_inv__11dc547e459c (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Pf Kc φ v s ⊗ₖ Qf Kc φ v s) * (Pi Kc φ v s ⊗ₖ Qi Kc φ v s) = 1 := by sorry

alias «Formalism».«L2».«G».«Pend».«kron_inv'» := P2M_Formalism_L2_G_Pend_kron_inv__11dc547e459c
