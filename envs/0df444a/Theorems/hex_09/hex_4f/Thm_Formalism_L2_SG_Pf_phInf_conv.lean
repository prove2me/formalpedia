-- Prove2me | Theorems.hex_09.hex_4f.Thm_Formalism_L2_SG_Pf_phInf_conv
-- name    : Formalism.L2.SG.Pf.phInf_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:40:56.042941+00:00
-- url     : https://prove2.me/theorems/094fa9e2-fa23-5ac5-8428-9cf6a0f9ea3f
-- title:
--   Pf: ph Inf conv
-- statement:
--   The Pf construction uses the ph Inf conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RowsProj.lean#L144-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RowsProj.lean#L144-L163

import Mathlib
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable (I : AutInst) {H : InfinitePlace I.F → Type} [∀ v, NormedAddCommGroup (H v)]
  [∀ v, InnerProductSpace ℂ (H v)] {σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)}
  {dv : InfinitePlace I.F → ℝ} {w : ∀ v, H v}

theorem Formalism.L2.SG.Pf.phInf_conv (hU : ∀ v, IsURepOn (UJset (I.ε v)) (σ v)) (hF : ∀ v, IsFdeg (Formalism.REAL.muG (I.ε v)) (σ v) (dv v))
    (hw : ∀ v, ‖w v‖ = 1) (y : I.Ginf) :
    ∫ g, phInf I σ w dv g * phInf I σ w dv (g⁻¹ * y) ∂(muInf I) = phInf I σ w dv y := by sorry
