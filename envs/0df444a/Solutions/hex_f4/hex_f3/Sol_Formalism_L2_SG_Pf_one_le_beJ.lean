-- Prove2me | solution 1 for Formalism.L2.SG.Pf.one_le_beJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:00.251413+00:00
-- url     : https://prove2.me/submissions/c0df9c9f-d964-4515-ba50-9161d6387a9c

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
theorem _root_.solution {t : Term V M r} (hF : Finite (BB H t)) : 1 ≤ beJ H t := by
  have hne : (Set.range (levC H t)).Nonempty := ⟨_, 0, rfl⟩
  have hfin : (Set.range (levC H t)).Finite := Set.finite_range _
  obtain ⟨c, hc⟩ := hne.csSup_mem hfin
  have : Nonempty {c : BB H t // levC H t c = Jmax H t} := ⟨⟨c, hc⟩⟩
  unfold beJ
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_pos).ne'
end Formalism.L2.SG.Pf
