-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierTop.topTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:08:19.020201+00:00
-- url     : https://prove2.me/submissions/190d3c32-8a1b-4a3c-aa61-b47b3bb43bf7

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Theorems.hex_93.hex_99.Thm_Formalism_L2_SG_Pf_CarrierTop_topTie_G
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierTop
theorem _root_.solution (S : Formalism.FourierDecayAlt.C.HidaSetting D.host.E Wp Wq) (u u' : D.what₂.Word) (sc : ℝ)
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (FdN FdN' : Set X.B.I.Ginf)
    (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (τ : Fin S.f ≃ InfinitePlace X.B.I.F)
    (hPG : Formalism.FourierDecayAlt.C.PropGram S (VtPt X u u' sc i0 i0' FdN FdN' νq))
    (hemb : ∀ j x, S.emb j (X.ιE x) = X.B.I.φ (τ j) x)
    (hG : ∀ j q, (S.pd j).G q = Complex.normSq (Formalism.FourierDecayAlt.D.ptLast q).2 - Tw (D := D) u * Tw (D := D) u') :
    TopTie X S u u' sc i0 i0' FdN FdN' νq τ := by
  exact ⟨hPG, hemb, topTie_G X S u u' τ hemb hG⟩
end Formalism.L2.SG.Pf.CarrierTop
