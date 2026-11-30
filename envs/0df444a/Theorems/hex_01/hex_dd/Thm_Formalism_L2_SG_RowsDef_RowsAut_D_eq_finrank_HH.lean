-- Prove2me | Theorems.hex_01.hex_dd.Thm_Formalism_L2_SG_RowsDef_RowsAut_D_eq_finrank_HH
-- name    : Formalism.L2.SG.RowsDef.RowsAut.D_eq_finrank_HH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:17.434306+00:00
-- url     : https://prove2.me/theorems/01dda551-5b9f-597a-9ebc-d1f752e6420d
-- title:
--   Rows Aut: D eq finrank HH
-- statement:
--   The Rows Aut construction uses the D eq finrank HH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L133-L143

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsDef
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
open Formalism.MainNotions.S

theorem Formalism.L2.SG.RowsDef.RowsAut.D_eq_finrank_HH (hB : RowsBij) (B : RowsAut) (dv : InfinitePlace B.I.F → ℝ)
    (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v)) (hIrr : ∀ v, IsIrredOn (UJset (B.I.ε v)) (B.σ v))
    (hF : ∀ v, IsFdeg (Formalism.REAL.muG (B.I.ε v)) (B.σ v) (dv v)) (hw : ∀ v, ‖B.w v‖ = 1)
    (hint : ∀ v, Integrable (phLoc (ε := B.I.ε v) (B.σ v) (B.w v) (dv v)) (Formalism.REAL.muG (B.I.ε v)))
    (T : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund)
    (hT : IsOpInt (muInf B.I) (fun g => B.R (g, 1)) (phInf B.I B.σ B.w dv) T) :
    B.D = Module.finrank ℂ (HHB B T) ∧
      Nonempty (B.I.eHom B.σs B.μf B.fund B.R B.Re ≃ₗ[ℂ] HHB B T) := by sorry
