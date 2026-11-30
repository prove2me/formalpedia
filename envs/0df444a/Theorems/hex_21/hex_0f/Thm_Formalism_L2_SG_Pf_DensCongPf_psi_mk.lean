-- Prove2me | Theorems.hex_21.hex_0f.Thm_Formalism_L2_SG_Pf_DensCongPf_psi_mk
-- name    : Formalism.L2.SG.Pf.DensCongPf.psi_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:47.310043+00:00
-- url     : https://prove2.me/theorems/210fe150-b12f-5ab8-81f1-f176909585cf
-- title:
--   Dens Cong Pf: psi mk
-- statement:
--   The Dens Cong Pf construction uses the psi mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DensCongPf.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DensCongPf.lean#L166-L176

import Mathlib
import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_71.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DensCongPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DensCongPf
open Formalism.MainNotions.S ValuativeRel
open scoped Matrix
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
  (H : Loc.HermSp M V) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.Pf.DensCongPf.psi_mk (abelian₂ : Submodule M.L.O V) (c : E) (A : Matrix ι ι E) (hAO : ∀ i j, A i j ∈ M.L.O) (v : ι → V) :
    psi H abelian₂ c A hAO (fun a => Submodule.Quotient.mk (p := H.smulLat c abelian₂) (v a)) =
      fun a => Submodule.Quotient.mk (p := H.smulLat c abelian₂) (act A v a) := by sorry
