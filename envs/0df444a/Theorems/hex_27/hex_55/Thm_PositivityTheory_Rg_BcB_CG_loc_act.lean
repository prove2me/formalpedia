-- Prove2me | Theorems.hex_27.hex_55.Thm_PositivityTheory_Rg_BcB_CG_loc_act
-- name    : PositivityTheory.Rg.BcB.CG.loc_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:49.635089+00:00
-- url     : https://prove2.me/theorems/275519c5-bc36-563c-8110-565f12b6d649
-- title:
--   CG: loc act
-- statement:
--   The CG construction uses the loc act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L184-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PActLoc.lean#L184-L251

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Topology
open GlobalTheory.CuspRep PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC.Bridge (along atW)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.loc_act (hMA : MultAlg) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
    (M : KMod n) (k : Mat n → (M.V →L[ℂ] M.V)) (val : Inf n → ℂ) (T : ℝ) (hk : IsMult μ M k val T) (χ : Inf n)
    (v : InfinitePlace E) (Φ : Ix M → GA E n → ℂ) (hsm : ∀ j, Φ j ∈ Sm E n)
    (heq : ∀ (h : GA E n) (u : Matrix.unitaryGroup (Fin n) ℂ) l,
      Φ l (h * infP n (Pi.mulSingle v (Unitary.toUnits u))) = ∑ j, ent M (M.ρ u⁻¹) l j * Φ j h)
    (heig : ∀ j g, IsEig χ (along v g (Φ j))) (g₀ : GA E n) (l : Ix M) :
    ∑ j, ∫ t : G n, ent M (k t.val) l j * Φ j (g₀ * infP n (Pi.mulSingle v t)) ∂μ = val χ * Φ l g₀ := by sorry
