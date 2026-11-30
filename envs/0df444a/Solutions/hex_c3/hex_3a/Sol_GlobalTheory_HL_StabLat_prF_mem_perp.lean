-- Prove2me | solution 1 for GlobalTheory.HL.StabLat.prF_mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:47:10.477802+00:00
-- url     : https://prove2.me/submissions/72d6d49c-79c2-4ee4-b07a-95506a4f06dd

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_46.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumStabilizerPreservesTermLatticeGoodPlace
import Theorems.hex_54.hex_27.Thm_GlobalTheory_HL_StabLat_perpX_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.StabLat
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
namespace GlobalTheory.HL.StabLat
theorem _root_.solution (Fr : FrameD H r) (y : V) : Fr.prF y ∈ H.perp (H.X Fr.f) :=
  perpX_of Fr (fun a => ng_prF_e (Fr := Fr) y a)
end GlobalTheory.HL.StabLat
