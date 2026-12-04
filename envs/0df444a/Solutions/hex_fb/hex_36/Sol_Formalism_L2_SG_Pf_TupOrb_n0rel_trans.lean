-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOrb.n0rel_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:14.633637+00:00
-- url     : https://prove2.me/submissions/862e4c2b-70c0-4f67-ad14-46db38bf50bf

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_0d.hex_a3.Thm_Formalism_L2_SG_Pf_TupOrb_flagStabilizer_mul_mem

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.TupOrb
theorem _root_.solution {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {F₁ F₂ F₃ : LFlag (VS D) D.R.rS T'} (h : CntLocal.NilradicalFlagMoved F0 Λ F₁ F₂) (h' : CntLocal.NilradicalFlagMoved F0 Λ F₂ F₃) :
    CntLocal.NilradicalFlagMoved F0 Λ F₁ F₃ := by
  obtain ⟨n, hn, he, hz⟩ := h
  obtain ⟨k, hk, he', hz'⟩ := h'
  refine ⟨k * n, flagStabilizer_mul_mem hk hn, fun a => ?_, ?_⟩
  · show k (n _) = _
    rw [he, he']
  · show k (n _) = _
    rw [hz, hz']
end Formalism.L2.SG.Pf.TupOrb
