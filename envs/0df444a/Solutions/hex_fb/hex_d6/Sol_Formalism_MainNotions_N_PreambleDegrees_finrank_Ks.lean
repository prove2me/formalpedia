-- Prove2me | solution 1 for Formalism.MainNotions.N.PreambleDegrees.finrank_Ks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:38:35.834138+00:00
-- url     : https://prove2.me/submissions/e477fc1d-a2a6-493f-b998-7e2c4894ae89

import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_ec.hex_bd.Thm_Formalism_MainNotions_N_PreambleDegrees_finrank_sup_adjoin
import Theorems.hex_6a.hex_f6.Thm_Formalism_MainNotions_N_PreambleDegrees_Ks_eq
import Theorems.hex_57.hex_71.Thm_Formalism_MainNotions_N_PreambleDegrees_Loc_natDegree_minpoly_eq
import Theorems.hex_e6.hex_1d.Thm_P2M_Formalism_MainNotions_N_PreambleDegrees_Loc__Q_primitive_9c1c10a2e5e5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PreambleDegrees
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.PreambleDegrees.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.PreambleDegrees
theorem _root_.solution (K : FinExt l) {s : ℕ} (hs : 0 < s) :
    finrank ℚ_[l] ↥(Ks K s) = finrank ℚ_[l] ↥(K0 K) * (l ^ (s - 1) * (l - 1)) := by
  have hz := ζQ_primitive l s
  rw [Ks_eq K s hz, finrank_sup_adjoin, natDegree_minpoly_eq (F := K0 K) inf_le_right hs hz,
    Nat.totient_prime_pow Fact.out hs]
end Formalism.MainNotions.N.PreambleDegrees
