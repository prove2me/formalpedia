-- Prove2me | solution 1 for Formalism.L2.SG.MassDataConc.inOrdinary_bC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:24:38.183434+00:00
-- url     : https://prove2.me/submissions/597d77fc-bf14-4c4b-9d1e-517b577a2155

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.MassDataConc
open Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
  (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X))
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (T : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (sd C Th : ℝ) (R : AnRest)
namespace Formalism.L2.SG.MassDataConc
theorem _root_.solution (h : L.localVolumeArchimedean ≠ 0) : (bC X hb hK FdN FdN' u u' X0 L T sd C Th R).InOrdinary := by
  have h' : (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).localVolumeArchimedean ≠ 0 := h
  unfold Formalism.FourierDecayAlt.S3.MassData.InOrdinary
  change (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).localVolumeArchimedean * (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μKo ^ 2 /
      ((normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μSo * (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μSo') / (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).localVolumeArchimedean =
    (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μKo ^ 2 / ((normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μSo * (normalizedFourierDecayDatum X hb hK FdN FdN' u u' X0 L T sd C Th R).μSo')
  rw [mul_div_assoc, mul_div_cancel_left₀ _ h']
end Formalism.L2.SG.MassDataConc
