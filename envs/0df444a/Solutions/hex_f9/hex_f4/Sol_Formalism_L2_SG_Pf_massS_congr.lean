-- Prove2me | solution 1 for Formalism.L2.SG.Pf.massS_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:16.508336+00:00
-- url     : https://prove2.me/submissions/9430346d-efad-4f31-a630-943526c0da46

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (R : Reps P) (d : Datum P) {S S' : Term V M r → Prop}
    (h : ∀ t ∈ R.RT d, (S t ↔ S' t)) : massS R d S = massS R d S' := by
  unfold massS
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight (fun t => and_congr_right (fun ht => h t ht)))
    (fun t => mu P t.1)
end Formalism.L2.SG.Pf
