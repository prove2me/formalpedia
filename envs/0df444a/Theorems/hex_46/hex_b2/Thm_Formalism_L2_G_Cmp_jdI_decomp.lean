-- Prove2me | Theorems.hex_46.hex_b2.Thm_Formalism_L2_G_Cmp_jdI_decomp
-- name    : Formalism.L2.G.Cmp.jdI_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:19.797851+00:00
-- url     : https://prove2.me/theorems/46b235f1-5a2a-516d-a91a-3e033e9b2626
-- title:
--   Cmp: jd I decomp
-- statement:
--   The Cmp construction uses the jd I decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/HRatInvOfTriv.lean#L112-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/HRatInvOfTriv.lean#L112-L172

import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_88.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)

theorem Formalism.L2.G.Cmp.jdI_decomp (reps : Finset (G.comp × G.P.Tup)) (hR : IsReps G reps)
    (Hv : G.P.Tup → Submodule G.O G.P.Xsp) (F : G.Fn) (hF : F ∈ G.funMod Hv) :
    F = ∑ r ∈ reps, delta G r.1 r.2 (F r.1 r.2) := by sorry
