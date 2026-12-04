-- Prove2me | solution 1 for GlobalTheory.Decompl.crd_gRW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:03:49.760104+00:00
-- url     : https://prove2.me/submissions/a3dd67bc-1da6-43ec-9fb3-f3feb13b7b1a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_d6.hex_f8.Thm_GlobalTheory_Decompl_crd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Decompl
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (g : GQ l) (i) (x : RW LL) :
    crd (basisO LL) i (AI.gRW LL g x) = AI.actWCbHom g (crd (basisO LL) i x) :=
  crd_map (basisO LL) (AI.actWCbHom g).toAlgHom i x
end GlobalTheory.Decompl
