-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_packet_of_row_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:56:42.623131+00:00
-- url     : https://prove2.me/submissions/bf631b67-4ff2-441c-ad1c-4dccd1ff932b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_e7.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_family_conclusion_of_row_bounds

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hCl : 1 ≤ sCl Fm) (hR : RowsF Fm C1 X Y) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 3) :
    VanishingOnXAndXPlus.KudlaFamilyStatement Fm C1 X Y c := by
  intro hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA'⟩ := hA
  exact family_conclusion_of_row_bounds Fm C1 X Y hCl
    (fun Cg cb Cu cT CT C0 A => (hA' Cg cb Cu cT CT C0 A).2.2.2.2.2.2.2.2.2.2.1)
    (fun Cg cb Cu cT CT C0 A => (hA' Cg cb Cu cT CT C0 A).2.2.2.2.2.2.2.2.2.2.2.2.2.1) hR hc0 hc
end Formalism.MainNotions.BridgeLemma
