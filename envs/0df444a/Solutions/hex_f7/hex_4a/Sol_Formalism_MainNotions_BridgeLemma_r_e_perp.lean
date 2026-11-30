-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.r_e_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:19.817592+00:00
-- url     : https://prove2.me/submissions/6a750516-70f4-4c9c-9a43-c5e7255bd04d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {T : E} (F : FlagG S r T) (a : Fin r) {y : S.V} (hy : y ∈ F.Xplus) : S.hT (F.e a) y = 0 := by
  have hle : F.Xplus ≤ LinearMap.ker (S.hT (F.e a)) := by
    unfold FlagG.Xplus FlagG.X
    rw [sup_le_iff, Submodule.span_le, Submodule.span_le]
    constructor
    · rintro _ ⟨b, rfl⟩
      exact LinearMap.mem_ker.mpr (F.e_iso a b)
    · rintro _ rfl
      exact LinearMap.mem_ker.mpr (F.z_orth a)
  exact LinearMap.mem_ker.mp (hle hy)
end Formalism.MainNotions.BridgeLemma
